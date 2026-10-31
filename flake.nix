{
  inputs.nixpkgs.url = "github:NixOS/nixpkgs/nixos-unstable";

  outputs = { self, nixpkgs }:
    let
      systems = [
        "x86_64-linux"
        "aarch64-linux"
        "x86_64-darwin"
        "aarch64-darwin"
      ];
      forAllSystems = nixpkgs.lib.genAttrs systems;
    in
    {
      devShells = forAllSystems (system:
        let
          pkgs = nixpkgs.legacyPackages.${system};
          hpkgs = pkgs.haskell.packages.ghc9123;
          # ghc wrapper keeping -lm away from a stray host /usr/lib/libm.so
          # (an ld script pinning an old nix glibc): always search the
          # shell's glibc too.
          ghcLdFix = pkgs.writeShellScriptBin "ghc" ''
            exec ${hpkgs.ghc}/bin/ghc "$@" -optl-L${pkgs.glibc}/lib
          '';
        in {
          default = pkgs.mkShell {
            packages = [
              ghcLdFix
              hpkgs.ghc
              pkgs.cabal-install
              hpkgs.haskell-language-server
            ];
            shellHook = ''
              export PATH="${ghcLdFix}/bin:$PATH"
            '';
          };
        });
    };
}
