---
title: Nash equilibria
description: Finite games, mixed strategies, Nash's improvement map, and why its fixed points are equilibria.
numbering:
  enumerator: "5.%s"
---

:::{div}
:class: bw-classic-intro

Nash's theorem says that every finite game has an equilibrium in mixed strategies. Given Brouwer's theorem for products of simplices, the proof is a single map: raise the weight of every strategy that would do better than the current mix, and renormalize. A fixed point of that map is an equilibrium.
:::

## Games

`````{tab-set}
````{tab-item} Mathematics
:sync: math

A game has a set $I$ of players, for each player $i$ a set $S_i$ of pure strategies, and payoff functions $g_i:\prod_jS_j\to\mathbb R$. A **finite game** has finitely many players, at least one, and finitely many strategies for each, at least one.
````

````{tab-item} Lean
:sync: lean

- [`Game`](https://github.com/math-xmum/Brouwer/blob/7ad618b835be4eec62dd38b8bb11c8764ae2da1d/Gametheory/Nash.lean#L15) {span .bw-lean-file}`Nash.lean`
- [`FinGame`](https://github.com/math-xmum/Brouwer/blob/7ad618b835be4eec62dd38b8bb11c8764ae2da1d/Gametheory/Nash.lean#L44) {span .bw-lean-file}`Nash.lean`
- [`Game.NashEquilibrium`](https://github.com/math-xmum/Brouwer/blob/7ad618b835be4eec62dd38b8bb11c8764ae2da1d/Gametheory/Nash.lean#L32) {span .bw-lean-file}`Nash.lean`

```lean
structure Game where
  I : Type u                         -- players
  HI : Inhabited I                   -- at least one player
  SS : I → Type u                    -- strategies of each player
  HSS (i : I) : Inhabited (SS i)     -- each has a strategy
  g : I → (Π i, SS i) → ℝ            -- payoffs

structure FinGame extends Game where
  FinI : Fintype I
  FinSS : ∀ i : I, Fintype (SS i)
```
````
`````

## Mixed strategies

`````{tab-set}
````{tab-item} Mathematics
:sync: math

A **mixed strategy** of player $i$ is a point $\sigma_i\in\Delta(S_i)$, a probability distribution on $S_i$. A profile $\sigma=(\sigma_i)_i$ lies in the product $\prod_i\Delta(S_i)$ of [Chapter 4](./products.md). Players randomize independently, so the expected payoff is
$$
u_i(\sigma)=\sum_{s\in\prod_jS_j}\Bigl(\prod_j\sigma_j(s_j)\Bigr)\,g_i(s).
$$
Write $(\tau,\sigma_{-i})$ for the profile $\sigma$ with player $i$'s strategy replaced by $\tau$, and $(a,\sigma_{-i})$ when $\tau$ is the pure strategy $a$.
````

````{tab-item} Lean
:sync: lean

- [`FinGame.mixed_g`](https://github.com/math-xmum/Brouwer/blob/7ad618b835be4eec62dd38b8bb11c8764ae2da1d/Gametheory/Nash.lean#L61) {span .bw-lean-file}`Nash.lean`

```lean
def mixed_g (i : G.I) (m : Π i, S (G.SS i)) : ℝ :=
  ∑ s : (Π j, G.SS j), (∏ j, m j (s j)) * (G.g i s)
```
````
`````

`````{tab-set}
````{tab-item} Mathematics
:sync: math

:::{prf:lemma} Linearity in one player
:label: lem-linear

$u_i(\tau,\sigma_{-i})=\sum_{a\in S_i}\tau(a)\,u_i(a,\sigma_{-i})$.
:::
````

````{tab-item} Lean
:sync: lean

- [`FinGame.mixed_g_linear`](https://github.com/math-xmum/Brouwer/blob/7ad618b835be4eec62dd38b8bb11c8764ae2da1d/Gametheory/Nash.lean#L63) {span .bw-lean-file}`Nash.lean`
````
`````

:::{div}
:class: bw-proof

{span .classic-runin}`Proof.` In the defining sum, the factor $\tau(s_i)$ is the only one that depends on player $i$. Group the terms by the value of $s_i$.
:::

`````{tab-set}
````{tab-item} Mathematics
:sync: math

:::{prf:definition} Mixed Nash equilibrium
:label: def-mixed-nash

A profile $\sigma$ is a **mixed Nash equilibrium** if $u_i(\sigma)\ge u_i(\tau,\sigma_{-i})$ for every player $i$ and every $\tau\in\Delta(S_i)$.
:::
````

````{tab-item} Lean
:sync: lean

- [`FinGame.mixedNashEquilibrium`](https://github.com/math-xmum/Brouwer/blob/7ad618b835be4eec62dd38b8bb11c8764ae2da1d/Gametheory/Nash.lean#L161) {span .bw-lean-file}`Nash.lean`

```lean
def mixedNashEquilibrium {G : FinGame} (x : G.mixedS) :=
  ∀ (i : G.I), ∀ (y : S (G.SS i)),
    G.mixed_g i x ≥ G.mixed_g i (update x i y)
```

`Function.update x i y` is the profile $(y,x_{-i})$, and `stdSimplex.pure a` is the pure strategy $a$ as a point of the simplex.
````
`````

## Nash's map

`````{tab-set}
````{tab-item} Mathematics
:sync: math

For a profile $\sigma$, player $i$ and strategy $a\in S_i$, the **gain** of switching to $a$ is
$$
\varphi_i(a)=\max\bigl(0,\ u_i(a,\sigma_{-i})-u_i(\sigma)\bigr).
$$
Nash's map adds the gains to the current weights and renormalizes:
$$
N(\sigma)_i(a)=\frac{\sigma_i(a)+\varphi_i(a)}{1+\sum_{b\in S_i}\varphi_i(b)}.
$$
The numerators are nonnegative and sum to the denominator, so $N(\sigma)_i\in\Delta(S_i)$. The denominator is at least $1$. Each piece is continuous in $\sigma$, so $N$ is continuous, and by [Chapter 4](./products.md) it has a fixed point.
````

````{tab-item} Lean
:sync: lean

- [`g_function`](https://github.com/math-xmum/Brouwer/blob/7ad618b835be4eec62dd38b8bb11c8764ae2da1d/Gametheory/Nash.lean#L373) {span .bw-lean-file}`Nash.lean`
- [`nash_map`](https://github.com/math-xmum/Brouwer/blob/7ad618b835be4eec62dd38b8bb11c8764ae2da1d/Gametheory/Nash.lean#L409) {span .bw-lean-file}`Nash.lean`
- [`nash_map_cont`](https://github.com/math-xmum/Brouwer/blob/7ad618b835be4eec62dd38b8bb11c8764ae2da1d/Gametheory/Nash.lean#L470) {span .bw-lean-file}`Nash.lean`

```lean
noncomputable abbrev g_function
    (i : G.I) (σ : G.mixedS) (a : G.SS i) : ℝ :=
  σ i a + max 0
    (mixed_g i (Function.update σ i (stdSimplex.pure a)) - mixed_g i σ)
```

Here `g_function i σ a` is the numerator $\sigma_i(a)+\varphi_i(a)$. Lean divides it by the sum of the numerators over $S_i$, which equals $1+\sum_b\varphi_i(b)$.
````
`````

## Fixed points are equilibria

`````{tab-set}
````{tab-item} Mathematics
:sync: math

:::{prf:theorem} Nash
:label: thm-nash

Every finite game has a mixed Nash equilibrium.
:::
````

````{tab-item} Lean
:sync: lean

- [`ExistsNashEq`](https://github.com/math-xmum/Brouwer/blob/7ad618b835be4eec62dd38b8bb11c8764ae2da1d/Gametheory/Nash.lean#L488) {span .bw-lean-file}`Nash.lean`
- [`stdSimplex.wsum_magic_ineq`](https://github.com/math-xmum/Brouwer/blob/7ad618b835be4eec62dd38b8bb11c8764ae2da1d/Gametheory/Simplex.lean#L84) {span .bw-lean-file}`Simplex.lean`

```lean
theorem ExistsNashEq : ∃ σ : G.mixedS, mixedNashEquilibrium σ := by
  obtain ⟨σ, hs⟩ := Brouwer.mixedGame (nash_map G) (nash_map_cont G)
  ...
```
````
`````

:::{div}
:class: bw-proof

{span .classic-runin}`Proof.` Let $\sigma$ be a fixed point of $N$ and fix a player $i$. Write $\Phi=\sum_b\varphi_i(b)$.

{span .classic-runin}`No pure deviation gains.` Suppose $\Phi>0$. The fixed-point equation $\sigma_i(a)(1+\Phi)=\sigma_i(a)+\varphi_i(a)$ gives $\sigma_i(a)\,\Phi=\varphi_i(a)$ for every $a$. By {prf:ref}`lem-linear`, $u_i(\sigma)$ is the average of the numbers $u_i(a,\sigma_{-i})$ with weights $\sigma_i(a)$. An average is at least one of the averaged numbers carrying positive weight, so some $a$ has $\sigma_i(a)>0$ and $u_i(a,\sigma_{-i})\le u_i(\sigma)$. For that $a$, $\varphi_i(a)=0$ while $\sigma_i(a)\,\Phi>0$, a contradiction. Hence $\Phi=0$, and $u_i(a,\sigma_{-i})\le u_i(\sigma)$ for every $a$.

{span .classic-runin}`No mixed deviation gains.` For $\tau\in\Delta(S_i)$, by {prf:ref}`lem-linear`, $u_i(\tau,\sigma_{-i})=\sum_a\tau(a)\,u_i(a,\sigma_{-i})\le u_i(\sigma)$.
:::

The step about averages is `stdSimplex.wsum_magic_ineq` in `Simplex.lean`: if a weighted sum $\sum_a\sigma(a)f(a)$ equals $c$, some $a$ has $\sigma(a)>0$ and $f(a)\le c$.

## A worked example

In matching pennies each player shows heads or tails. Player 1 wins $1$ from player 2 if the coins match and loses $1$ otherwise. Start from the profile where both play heads.

- Player 1 is winning, so every gain is $0$ and $N(\sigma)_1=(1,0)$.
- Player 2 gets $-1$ and would get $+1$ with tails, so $\varphi_2=(0,2)$ and $N(\sigma)_2=\bigl(\tfrac13,\tfrac23\bigr)$.

The map moves player 2 toward the better reply. At the profile where both mix $\bigl(\tfrac12,\tfrac12\bigr)$, every pure strategy earns $0$, every gain is $0$, and the profile is fixed. It is the unique equilibrium.

Iterating $N$ need not converge to an equilibrium. The theorem only says that a fixed point exists. Its proof, through compactness and `Classical.choice`, does not compute one.

## Exercises

1. Check that the uniform profile is a fixed point of $N$ for rock–paper–scissors.

   :::{dropdown} Answer
   Against a uniform opponent every pure strategy wins, draws and loses with probability $1/3$ each, so it earns the same as the uniform mix. All gains vanish and $N$ fixes the profile.
   :::

2. Why does the denominator contain $1+{}$ rather than only $\sum_b\varphi_i(b)$?

   :::{dropdown} Answer
   The numerators $\sigma_i(a)+\varphi_i(a)$ sum to $1+\sum_b\varphi_i(b)$, so this is the normalizing constant. It is also at least $1$, so the map is defined and continuous everywhere, including where all gains vanish.
   :::

3. In the proof, why does it suffice to rule out pure deviations?

   :::{dropdown} Answer
   By {prf:ref}`lem-linear`, the payoff of a mixed deviation is an average of payoffs of pure deviations. An average of numbers at most $u_i(\sigma)$ is at most $u_i(\sigma)$. In Lean this is the first branch of the proof of `ExistsNashEq`, which uses `mixed_g_linear` and a pure strategy of maximal payoff.
   :::
