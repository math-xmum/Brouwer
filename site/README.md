# Course site

The source of the learning site for this formalization, built with
[MyST](https://mystmd.org) and published to GitHub Pages by
[`.github/workflows/pages.yml`](../.github/workflows/pages.yml).

## Preview locally

Use Node 22 and run these commands from this folder.

```sh
npm ci
npm run start
```

`npm run build` writes the static site to `_build/html`.

## Figures

The worked examples and the SVG figures in `assets/` come from two
standard-library Python scripts that repeat the Lean construction on small
grids. Regenerate the figures from this folder with

```sh
python3 scripts/figures.py
```

`scripts/scarf_example.py 3 2` lists the rooms of the six-point example.
