# Core definitions and theorem statements

[Paper index](statements.md) · [Complete Lean source](https://raw.githubusercontent.com/intern233/spherical-riesz-separation-and-covering/main/C27Core.lean) · [Unit-sphere statement](../Riesz.lean)

GitHub limits previews of large files. These excerpts reproduce selected definitions and theorem headers in [C27Core.lean](../C27Core.lean). Each line number identifies the beginning of an excerpt in that file. Headers omit the proof term and retain the variables and notation from the surrounding sections. To inspect the fully elaborated type, run `#check` on the qualified name after `import Riesz`.

## Definitions

### Configurations and comparisons

`C27Core.lean` line 14

```lean
abbrev V (d : ℕ) := EuclideanSpace ℝ (Fin (d + 1))

def phi (s r : ℝ) := if s = 0 then -Real.log r else r ^ (-s) / s

variable {d N : ℕ} {X : Fin N → V d} {s R D : ℝ}

def deleted (s : ℝ) (X : Fin N → V d) (i : Fin N) (y : V d) :=
  ∑ j ∈ univ.erase i, phi s (dist y (X j))

def energy (s : ℝ) (X : Fin N → V d) :=
  ∑ i, deleted s X i (X i)

structure Admissible (s R : ℝ) (X : Fin N → V d) : Prop where
  sphere : ∀ i, ‖X i‖ = R
  distinct : 0 ≤ s → Function.Injective X

structure Stable (s R D : ℝ) (X : Fin N → V d) : Prop extends Admissible s R X where
  nonneg : 0 ≤ D
  compare : ∀ i y, ‖y‖ = R → (0 ≤ s → ∀ j, j ≠ i → y ≠ X j) →
    deleted s X i (X i) ≤ deleted s X i y + D

structure Optimal (s R : ℝ) (X : Fin N → V d) : Prop extends Admissible s R X where
  minimal : ∀ Y : Fin N → V d, Admissible s R Y → energy s X ≤ energy s Y

def Separated (X : Fin N → V d) (δ : ℝ) :=
  ∀ i j, i ≠ j → δ ≤ dist (X i) (X j)

def Covers (R : ℝ) (X : Fin N → V d) (r : ℝ) :=
  ∀ y, ‖y‖ = R → ∃ i, dist y (X i) ≤ r
```

### Bounds

`C27Core.lean` line 440

```lean
def Bounds (R : ℝ) (X : Fin N → V d) (c C : ℝ) :=
  Separated X c ∧ Covers R X C
```

### AreaBound

`C27Core.lean` line 2294

```lean
def AreaBound (d : ℕ) (s D ω : ℝ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (N : ℕ) (R : ℝ) (X : Fin N → V d), 2 ≤ N → 0 < R → (N:ℝ) = ω*R^d →
      Stable s R D X → Bounds R X c C
```

### EpsilonStable

`C27Core.lean` line 2381

```lean
def EpsilonStable (s R ε : ℝ) (X : Fin N → V d) :=
  Function.Injective X ∧ (∀ i, ‖X i‖ = R) ∧
    ∀ i y, ‖y‖ = R → (∀ j, j ≠ i → y ≠ X j) →
      site s X i ≤ (∑ j ∈ univ.erase i, dist y (X j)^(-s)) + ε
```

### Sobolev quadrature

`C27Core.lean` line 18314

```lean
def sw (d : ℕ) (τ : ℝ) (i : ℕ) := (1+wave d i)^τ
def SobBall (τ : ℝ) (f : V d → ℝ) : Prop :=
  Continuous f ∧ ∀ s : Finset ℕ, (∑ i ∈ s, sw d τ i * sqNorm (harmonic i f)) ≤ 1
def quadErr (X : Fin N → V d) (f : V d → ℝ) :=
  nodeMean X f - ∫ z, f z ∂unitSurf d
def QuadBound (τ : ℝ) (X : Fin N → V d) (E : ℝ) : Prop :=
  0 ≤ E ∧ ∀ f, SobBall τ f → |quadErr X f| ≤ E
def spectralError (τ : ℝ) (X : Fin N → V d) :=
  sSup {a : ℝ | ∃ f, SobBall τ f ∧ a = |quadErr X f|}
```

### QuadRate

`C27Core.lean` line 20870

```lean
def QuadRate (d : ℕ) (ω s D τ : ℝ) (v : ℝ → ℝ) : Prop :=
  ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ {N : ℕ} {X : Fin N → V d} {R : ℝ},
    2≤N → 0<R → (N:ℝ)=ω*R^d → (∀ i, ‖X i‖=1) → Stable s R D (dilate R X) →
    c*R^(-τ) ≤ spectralError τ X ∧ spectralError τ X ≤ C*v R ∧
    QuadBound τ X (spectralError τ X)
```

### Stationary

`C27Core.lean` line 24457

```lean
def Stationary (s : ℝ) (X : Fin N → V d) : Prop :=
  ∀ i v, ⟪X i,v⟫ = 0 →
    (∑ j ∈ Finset.univ.erase i, ⟪v,X j⟫ * dist (X i) (X j)^(-(s+2))) = 0
```

### Realizes

`C27Core.lean` line 25093

```lean
def Realizes (d : ℕ) (ω s D τ : ℝ) (Q T : ℝ → ℝ) : Prop :=
  ∃ c C b R₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < b ∧ 1 ≤ R₀ ∧
    ∀ {N : ℕ} {R : ℝ}, 2 ≤ N → R₀ ≤ R → (N:ℝ)=ω*R^d →
    ∃ X : Fin N → V d, (∀ i, ‖X i‖=1) ∧ Stable s R D (dilate R X) ∧
      Bounds R (dilate R X) c C ∧
      b*Q R ≤ spectralError τ X ∧
      ENNReal.ofReal (b*T R) ≤ wInfinity R (nodes (dilate R X)) (surface d R ω)
```

### CapFloor

`C27Core.lean` line 28444

```lean
def CapFloor (d : ℕ) (ω s D : ℝ) (W : ℝ → ℝ) : Prop :=
  ∃ c C b A : ℝ, 0 < c ∧ 0 < C ∧ 0 < b ∧ 1 ≤ A ∧
  ∀ {N : ℕ} {R H : ℝ}, 2 ≤ N → A ≤ H → H ≤ R → (N:ℝ)=ω*R^d →
    ∃ (X : Fin N → V d) (x : V d) (t : ℝ),
      Stable s R D X ∧ Bounds R X c C ∧ ‖x‖=R ∧ H/2 ≤ t ∧ t ≤ H ∧
      b * W H ≤ |((arcNodes R X x t).card:ℝ) - (surface d R ω).real (geoCap x R t)|
```

### BoundsAt

`C27Core.lean` line 47345

```lean
def BoundsAt (s R ω a C : ℝ) (X : Fin N → V d) : Prop :=
  ∀ z : V d, ‖z‖=R →
    (∑ i, exp (a*|deleted s X i (X i) - phiMean R ω s z|)) ≤ C*N ∧
    (∀ i j, |deleted s X i (X i)-deleted s X j (X j)| ≤ C*log (2+dist (X i) (X j))) ∧
    Integrable (fun x => exp (a*|partialPhi s X Finset.univ x-phiMean R ω s z|))
      (surface d R ω) ∧
    (∫ x, exp (a*|partialPhi s X Finset.univ x-phiMean R ω s z|) ∂surface d R ω) ≤ C*N ∧
    Integrable (fun x => (partialPhi s X Finset.univ x-phiMean R ω s z)^2)
      (surface d R ω) ∧
    (∫ x, (partialPhi s X Finset.univ x-phiMean R ω s z)^2 ∂surface d R ω) ≤ C*N
```

### Pattern

`C27Core.lean` line 49231

```lean
structure Pattern (d : ℕ) where
  n : ℕ
  basis : Frame d
  site : Fin n → Flat d
  weight : Fin n → ℝ
```

### Simple configurations

`C27Core.lean` line 49251

```lean
def Separate (Y : Pattern d) :=
  ∀ j k : Fin Y.n, ∀ i, node Y.basis i + (Y.site k-Y.site j) = 0 → j=k ∧ i=0
def Simple (Y : Pattern d) := Y.Separate ∧ ∀ j, Y.weight j=1
```

### Periodic admissibility

`C27Core.lean` line 49735

```lean
def Admissible (Y : Pattern d) := Y.Simple ∧ Y.density=1

def cubic (Y : Pattern d) (P : ℝ) :=
  0<P ∧ ∀ x : Flat d, ‖Y.basis x‖ = P*‖x‖
```

### Periodic constants

`C27Core.lean` line 49759

```lean
def values (d : ℕ) (e : Pattern d → ℝ) := e '' {Y | Y.Admissible}
def trunc (d : ℕ) (s T : ℝ) := sInf (values d (fun Y => Y.partialCost s T))
def ground (d : ℕ) (s : ℝ) := sInf (values d (fun Y => Y.cost s))
```

### Rate

`C27Core.lean` line 52034

```lean
structure Rate (d : ℕ) (s T C p : ℝ) : Prop where
  gap : 0≤ground d s-trunc d s T
  bound : ground d s-trunc d s T≤C*T^(-p)
  cell : ∃ (Y : Pattern d) (P : ℝ), Y.Admissible ∧ Y.cubic P ∧
    T≤C*P ∧ P≤C*T ∧ Y.cost s ≤ ground d s+C*T^(-p)
```

### Support

`C27Core.lean` line 59299

```lean
def Support (F : ℝ → ℝ) (s r C : ℝ) :=
  ∃ (H : ℂ → ℂ) (L : ℝ), DifferentiableOn ℂ H (ball (s:ℂ) r) ∧
    (∀ z∈ball (s:ℂ) r, ‖H z‖≤C) ∧ H s=F s ∧ |L|≤C ∧
    ∀ v : ℝ, |v-s|<r → (H v).im=0 ∧ F v≤(H v).re ∧
      F v≤F s+L*(v-s)+C*(v-s)^2
```

### UniformSupport

`C27Core.lean` line 59341

```lean
def UniformSupport (F : ℝ → ℝ) (a b : ℝ) :=
  ∃ r C : ℝ, 0<r ∧ 0<C ∧ ∀ s, s∈Icc a b → Support F s r C
```

### Semi

`C27Core.lean` line 59391

```lean
def Semi (F : ℝ → ℝ) (a b : ℝ) := ∃ C : ℝ, 0<C ∧
  ConvexOn ℝ (Icc a b) (fun x => C*x^2-F x)
```

## Theorem 1 · Separation and covering

### C27.all_area

`C27Core.lean` line 13284

```lean
theorem all_area (hd : 2 ≤ d) (hs : -2 < s) (hω : 0 < ω) : AreaBound d s 0 ω
```

### C27.all_unit

`C27Core.lean` line 13291

```lean
theorem all_unit (hd : 2 ≤ d) (hs : -2 < s) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (N : ℕ) (X : Fin N → V d), 2 ≤ N →
      Stable s 1 0 X → Bounds 1 X (c*(N:ℝ)^(-1/(d:ℝ))) (C*(N:ℝ)^(-1/(d:ℝ)))
```

### C27.all_global_unit

`C27Core.lean` line 13296

```lean
theorem all_global_unit (hd : 2 ≤ d) (hs : -2 < s) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (N : ℕ) (X : Fin N → V d), 2 ≤ N →
      Optimal s 1 X → Bounds 1 X (c*(N:ℝ)^(-1/(d:ℝ))) (C*(N:ℝ)^(-1/(d:ℝ)))
```

### C27.sharp_unit

`C27Core.lean` line 74203

```lean
theorem sharp_unit (hd : 2≤d) (hs : -2<s) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ {N : ℕ} {X : Fin N → V d},
      2≤N → Stable s 1 0 X →
      let r := (N:ℝ)^(-1/(d:ℝ))
      Separated X (c*r) ∧ (∃ i j, i≠j ∧ dist (X i) (X j)≤C*r) ∧
      Covers 1 X (C*r) ∧ (∃ z : V d, ‖z‖=1 ∧ ∀ i, c*r < dist z (X i))
```

### C27.optimal_exists

`C27Core.lean` line 24407

```lean
theorem optimal_exists (hd : 1 ≤ d) (hR : 0 < R) (hN : 2 ≤ N) (s : ℝ) :
    ∃ X : Fin N → V d, Optimal s R X
```

### C27.Optimal.stable

`C27Core.lean` line 60

```lean
theorem Optimal.stable (h : Optimal s R X) : Stable s R 0 X
```

## Theorem 2 · Low exponents

### C27.low_approx_area

`C27Core.lean` line 13245

```lean
theorem low_approx_area (hd : 2 ≤ d) (hs : -2 < s) (hu : s < (d:ℝ)-2)
    (hω : 0 < ω) (hD : 0 ≤ D) :
    ∃ c C E : ℝ, 0 < c ∧ 0 < C ∧ 0 < E ∧ (0 ≤ s → D ≤ E) ∧
      ∀ {N : ℕ} {R F : ℝ} {X : Fin N → V d}, 2 ≤ N → 0 < R → (N:ℝ)=ω*R^d →
        Stable s R F X → F ≤ D → Covers R X C ∧ (F ≤ E → Separated X c)
```

### C27.low_unit_error

`C27Core.lean` line 13695

```lean
theorem low_unit_error (hd : 2 ≤ d) (hω : 0 < ω) (hb : s+2=b) (hp : 0 < b)
    (hu : b < d) (hD : 0 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ} {R : ℝ} {X : Fin N → V d},
      0 < R → (N:ℝ)=ω*R^d → Stable s R D X → ∀ y, ‖y‖=R →
      (∫ x in arcBall R y 1, |raw b X univ x - powerMean R ω b y| ∂surface d R ω) ≤ C ∧
      -C ≤ raw b X univ y - powerMean R ω b y
```

### C27.low_delete_lower

`C27Core.lean` line 13561

```lean
theorem low_delete_lower (hd : 2 ≤ d) (hω : 0 < ω) (hb : s+2=b) (hp : 0 < b)
    (hu : b < d) (hD : 0 ≤ D) (K : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ} {R : ℝ} {X : Fin N → V d},
      0 < R → (N:ℝ)=ω*R^d → Stable s R D X → ∀ x, ‖x‖=R →
      ∀ U : Finset (Fin N), (Uᶜ).card ≤ K → -C ≤ raw b X U x - powerMean R ω b x
```

### C27.low_fixed_radius

`C27Core.lean` line 13727

```lean
theorem low_fixed_radius (hd : 2 ≤ d) (hω : 0 < ω) (hb : s+2=b) (hp : 0 < b)
    (hu : b < d) (hD : 0 ≤ D) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ} {R : ℝ} {X : Fin N → V d},
      0 < R → (N:ℝ)=ω*R^d → Stable s R D X → ∀ x, ‖x‖=R →
      ((arcNodes R X x a).card:ℝ) ≤ C ∧
      |raw b X (arcNodes R X x a)ᶜ x - powerMean R ω b x| ≤ C
```

## Theorem 5 · Critical and adjacent exponents

### C27.local_epsilon

`C27Core.lean` line 3451

```lean
theorem local_epsilon (hd : 1 ≤ d) (hs : 0 < s) (hl : (d:ℝ)-2 ≤ s)
    (hω : 0 < ω) (he : 0 ≤ ε) (hhigh : (d:ℝ) < s → ε = 0) :
    EpsilonBound d s ε ω
```

### C27.local_area

`C27Core.lean` line 3438

```lean
theorem local_area (hd : 1 ≤ d) (hs : 0 ≤ s) (hl : (d:ℝ)-2 ≤ s)
    (hlog : s = 0 → d = 2) (hω : 0 < ω) (hD : 0 ≤ D) (hhigh : (d:ℝ) < s → D = 0) :
    AreaBound d s D ω
```

### C27.log_two

`C27Core.lean` line 3457

```lean
theorem log_two (hω : 0 < ω) (he : 0 ≤ ε) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (N : ℕ) (R : ℝ) (X : Fin N → V 2), 2 ≤ N → 0 < R → (N:ℝ)=ω*R^2 →
        Stable 0 R ε X → Separated X c ∧ ∀ y, ‖y‖ = R → ∃ i, arc R y (X i) ≤ C
```

### C27.critical_discrepancy

`C27Core.lean` line 4677

```lean
theorem critical_discrepancy (hd : 1 ≤ d) (hω : 0 < ω) (he : 0 ≤ ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (R : ℝ) (X : Fin N → V d), 0 < N → 0 < R →
      (N:ℝ)=ω*R^d → EpsilonStable d R ε X → ∀ x, ‖x‖ = R → ∀ h, 2 ≤ h → h ≤ R →
      |((Finset.univ.filter (fun i => arc R x (X i) < h)).card:ℝ) -
        (surface d R ω).real (geoCap x R h)| ≤ C * h^d / Real.log h
```

## Theorem 6 · Deleted potential and transport

### C27.high_deleted

`C27Core.lean` line 14080

```lean
theorem high_deleted (hd : 2 ≤ d) (hs : 0 < s) (hl : (d:ℝ)-2 ≤ s)
    (hu : s < d) (hω : 0 < ω) (hD : 0 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ} {R : ℝ} {X : Fin N → V d},
      2 ≤ N → 0 < R → (N:ℝ)=ω*R^d → Stable s R D X →
      ∀ x, ‖x‖=R → ∀ i, Nearest X x i → |deleted s X i x - phiMean R ω s x| ≤ C
```

### C27.high_log_deleted

`C27Core.lean` line 14200

```lean
theorem high_log_deleted (hd : d=2) (hω : 0 < ω) (hD : 0 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ} {R : ℝ} {X : Fin N → V d},
      2 ≤ N → 0 < R → (N:ℝ)=ω*R^d → Stable 0 R D X →
      ∀ x y, ‖x‖=R → ‖y‖=R → ∀ i j, Nearest X x i → Nearest X y j →
      |deleted 0 X i x - deleted 0 X j y| ≤ C*log (2+arc R x y)
```

### C27.high_transport

`C27Core.lean` line 17092

```lean
theorem high_transport (hd : 2 ≤ d) (hω : 0 < ω) (hl : (d:ℝ)-2 ≤ s)
    (hu : s < d) (hD : 0 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ} {R : ℝ} {X : Fin N → V d},
      2 ≤ N → 0 < R → (N:ℝ)=ω*R^d → Stable s R D X →
      Moves R (C * edgeRate ((d:ℝ)-s) R) (nodes X) (surface d R ω) ∧
      wInfinity R (nodes X) (surface d R ω) ≤ ENNReal.ofReal (C * edgeRate ((d:ℝ)-s) R)
```

### C27.high_discrepancy

`C27Core.lean` line 17419

```lean
theorem high_discrepancy (hd : 2 ≤ d) (hω : 0 < ω) (hl : (d:ℝ)-2 ≤ s)
    (hu : s < d) (hD : 0 ≤ D) :
    ∃ A : ℝ, 0 < A ∧ ∀ {N : ℕ} {R : ℝ} {X : Fin N → V d},
      2 ≤ N → 0 < R → (N:ℝ)=ω*R^d → Stable s R D X →
      ∀ x, ‖x‖=R → ∀ T : ℝ, 1 ≤ T → T ≤ R →
      |((Finset.univ.filter (fun i => arc R x (X i) < T)).card:ℝ) -
        (surface d R ω).real (geoCap x R T)| ≤
        A*T^(d-1)*edgeRate ((d:ℝ)-s) T
```

## Theorem 7 · Sobolev quadrature

### C27.universal_lower

`C27Core.lean` line 18865

```lean
theorem universal_lower (hd : 1 ≤ d) (hω : 0<ω) (ht : 0≤τ) :
    ∃ c : ℝ, 0<c ∧ ∀ {N : ℕ} {X : Fin N → V d} {R E : ℝ},
      0<N → 0<R → (N:ℝ)=ω*R^d → (∀ i, ‖X i‖=1) → QuadBound τ X E → c * R^(-τ) ≤ E
```

### C27.positive_quadrature

`C27Core.lean` line 19895

```lean
theorem positive_quadrature (hd : 2≤d) (hω : 0<ω) (hs : 0<s)
    (hu : s<d) (hD : 0≤D) (ht : (d:ℝ)<2*τ) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ {N : ℕ} {X : Fin N → V d} {R : ℝ},
      2≤N → 0<R → (N:ℝ)=ω*R^d → (∀ i, ‖X i‖=1) → Stable s R D (dilate R X) →
      c*R^(-τ) ≤ spectralError τ X ∧ spectralError τ X ≤ C*R^(-min τ ((d:ℝ)-s)) ∧
      QuadBound τ X (spectralError τ X)
```

### C27.log_below

`C27Core.lean` line 21196

```lean
theorem log_below (hd : 2≤d) (hω : 0<ω) (hD : 0≤D)
    (ht : (d:ℝ)<2*τ) (hu : τ<d) : QuadRate d ω 0 D τ (fun R => R^(-τ))
```

### C27.log_above

`C27Core.lean` line 21249

```lean
theorem log_above (hd : 2≤d) (hω : 0<ω) (hD : 0≤D) (ht : (d:ℝ)≤τ) :
    QuadRate d ω 0 D τ (fun R => log (2+R)*R^(-(d:ℝ)))
```

### C27.Lift.Green.log_stationary_two

`C27Core.lean` line 48689

```lean
theorem log_stationary_two (hω : 0<ω) (hD : 0≤D) (ht : 1<τ) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ {N : ℕ} {X : Fin N → V 2} {R : ℝ},
      2≤N → 0<R → (N:ℝ)=ω*R^2 → (∀ i, ‖X i‖=1) → Stable 0 R D (dilate R X) →
      Stationary 0 (dilate R X) →
      c*R^(-τ) ≤ spectralError τ X ∧ spectralError τ X ≤ C*R^(-min τ 2) ∧
      QuadBound τ X (spectralError τ X)
```

## Theorem 8 · Derivatives and smooth tests

### C27.Jets.sphere_derivatives

`C27Core.lean` line 73793

```lean
theorem sphere_derivatives (hd : 2≤d) (hΩ : 0<Ω) (hs : -2<s)
    (hu : s<(d:ℝ)-2) (hD : 0≤D) (ha : 0<a) {j : ℕ} (hj : 0<j) :
    ∃ C : ℝ, 0<C ∧ ∀ {N : ℕ} {R : ℝ} {X : Fin N → V d},
      2≤N → 0<R → (N:ℝ)=Ω*R^d → Stable s R D X →
      ∀ x, ‖x‖=R →
      let S := (Finset.univ.filter (fun i => arc R x (X i) < a))ᶜ
      ‖cov R (partialPhi s X S) j x‖ +
        (∑ i ∈ range (j+1), ‖cov R (fun y => raw (s+2) X S y-powerMean R Ω (s+2) x) i x‖) ≤ C
```

### C27.low_transport

`C27Core.lean` line 17106

```lean
theorem low_transport (hd : 2 ≤ d) (hω : 0 < ω) (hs : -2 < s)
    (hl : s < (d:ℝ)-2) (hD : 0 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ} {R : ℝ} {X : Fin N → V d},
      2 ≤ N → 0 < R → (N:ℝ)=ω*R^d → Stable s R D X →
      Moves R C ((N:ℝ≥0∞)⁻¹ • nodes X) ((N:ℝ≥0∞)⁻¹ • surface d R ω)
```

### C27.Jets.estimate

`C27Core.lean` line 72820

```lean
theorem estimate (hd : 2 ≤ d) (hΩ : 0 < Ω) (hs : -2 < s) (hu : s < d)
    (hD : 0 ≤ D) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ} {R : ℝ} {X : Fin N → V d},
      2 ≤ N → 1 ≤ R → (N:ℝ)=Ω*R^d → Stable s R D X →
      ∀ T, 1 ≤ T → T ≤ R → ∀ z, ‖z‖=R → ∀ B : ℝ, 0 ≤ B →
      ∀ f : V d → ℝ, Test (d+1) R T A B z f →
        |defect R Ω X f| ≤ C * B * fee s T
```

### C27.Jets.estimate_exact

`C27Core.lean` line 72858

```lean
theorem estimate_exact (hd : 2 ≤ d) (hΩ : 0 < Ω) (hs : -2 < s) (hu : s < d) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ} {R : ℝ} {X : Fin N → V d},
      2 ≤ N → 1 ≤ R → (N:ℝ)=Ω*R^d → Stable s R 0 X →
      ∀ T, 1 ≤ T → T ≤ R → ∀ z, ‖z‖=R → ∀ B : ℝ, 0 ≤ B →
      ∀ f : V d → ℝ, Test (d+3) R T A B z f →
        |defect R Ω X f| ≤ C * B * T^s
```

### C27.Jets.estimate_stationary

`C27Core.lean` line 72839

```lean
theorem estimate_stationary (hd : 2 ≤ d) (hΩ : 0 < Ω) (hs : -2 < s) (hδ : 0<δ) (hs' : s≤0)
    (hD : 0 ≤ D) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ} {R : ℝ} {X : Fin N → V d},
      2 ≤ N → 1 ≤ R → (N:ℝ)=Ω*R^d → Stable s R D X → Separated X δ → Stationary s X →
      ∀ T, 1 ≤ T → T ≤ R → ∀ z, ‖z‖=R → ∀ B : ℝ, 0 ≤ B →
      ∀ f : V d → ℝ, Test (d+3) R T A B z f →
        |defect R Ω X f| ≤ C * B * T^s
```

## Theorem 9 · Site potentials and endpoint bounds

### C27.positive_node_exp_all

`C27Core.lean` line 73894

```lean
theorem positive_node_exp_all (hd : 2 ≤ d) (hω : 0 < ω) (hs : 0 < s) (hu : s < d)
    (hD : 0 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ} {R : ℝ} {X : Fin N → V d},
      2 ≤ N → 0 < R → (N:ℝ)=ω*R^d → Stable s R D X →
      ∀ x : V d, ‖x‖=R →
        (∑ i, exp |deleted s X i (X i)-phiMean R ω s x|) ≤ (N:ℝ)*C ∧
        ∀ i j, |deleted s X i (X i)-deleted s X j (X j)| ≤ C*log (2+dist (X i) (X j))
```

### C27.positive_square_all

`C27Core.lean` line 73933

```lean
theorem positive_square_all (hd : 2 ≤ d) (hω : 0 < ω) (hs : 0 < s) (hu : 2*s < d)
    (hD : 0 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ} {R : ℝ} {X : Fin N → V d},
      2 ≤ N → 0 < R → (N:ℝ)=ω*R^d → Stable s R D X →
      ∀ x : V d, ‖x‖=R →
        Integrable (fun z => (partialPhi s X Finset.univ z - phiMean R ω s x)^2)
          (surface d R ω) ∧
        (∫ z, (partialPhi s X Finset.univ z - phiMean R ω s x)^2 ∂surface d R ω) ≤
          (N:ℝ)*C
```

### C27.Lift.Green.stationary_low_all

`C27Core.lean` line 74125

```lean
theorem stationary_low_all (hd : 2≤d) (hω : 0<ω) (hs : -2<s) (hs' : s≤0)
    (hD : 0≤D) (hδ : 0<δ) :
    ∃ a C : ℝ, 0<a ∧ 0<C ∧ ∀ {N : ℕ} {R : ℝ} {X : Fin N → V d},
      2≤N → 0<R → (N:ℝ)=ω*R^d → Stable s R D X → Separated X δ →
      Stationary s X → BoundsAt s R ω a C X
```

### C27.Lift.Green.stationary_quadrature

`C27Core.lean` line 47673

```lean
theorem stationary_quadrature (hd : 2≤d) (hω : 0<ω) (hs : -2<s)
    (hs₀ : s≤0) (hD : 0≤D) (hδ : 0<δ) (ht : (d:ℝ)<2*τ) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ {N : ℕ} {X : Fin N → V d} {R : ℝ},
      2≤N → 0<R → (N:ℝ)=ω*R^d → (∀ i, ‖X i‖=1) → Stable s R D (dilate R X) →
      Separated (dilate R X) δ → Stationary s (dilate R X) →
      c*R^(-τ) ≤ spectralError τ X ∧ spectralError τ X ≤ C*R^(-min τ ((d:ℝ)-s)) ∧
      QuadBound τ X (spectralError τ X)
```

### C27.Lift.Green.exact_quadrature

`C27Core.lean` line 47705

```lean
theorem exact_quadrature (hd : 2≤d) (hω : 0<ω) (hs : -2<s)
    (hu : s<d) (ht : (d:ℝ)<2*τ) :
    QuadRate d ω s 0 τ (fun R => R^(-min τ ((d:ℝ)-s)))
```

### C27.Lift.Green.exact_low_all

`C27Core.lean` line 74140

```lean
theorem exact_low_all (hd : 2≤d) (hω : 0<ω) (hs : -2<s) (hs' : s≤0) :
    ∃ a C : ℝ, 0<a ∧ 0<C ∧ ∀ {N : ℕ} {R : ℝ} {X : Fin N → V d},
      2≤N → 0<R → (N:ℝ)=ω*R^d → Stable s R 0 X → BoundsAt s R ω a C X
```

## Theorem 10 · Worst cases at fixed tolerance

### C27.critical_transport_floor

`C27Core.lean` line 35836

```lean
theorem critical_transport_floor (hd : 2 ≤ d) (hω : 0 < ω) (hD : 0 < D) :
    ∃ c C b A : ℝ, 0 < c ∧ 0 < C ∧ 0 < b ∧ 1 ≤ A ∧
      ∀ {N : ℕ} {R : ℝ}, 2 ≤ N → A ≤ R → (N:ℝ)=ω*R^d →
      ∃ X : Fin N → V d, Stable ((d:ℝ)-1) R D X ∧ Bounds R X c C ∧
      ENNReal.ofReal (b*log (2+R)) ≤ wInfinity R (nodes X) (surface d R ω)
```

### C27.thin_cap_floor

`C27Core.lean` line 32692

```lean
theorem thin_cap_floor (hd : 2 ≤ d) (hω : 0 < ω) (hs : -2 < s) (hu : s < d)
    (hD : 0 < D) : CapFloor d ω s D (fun H => H^(d-1))
```

### C27.short_critical_floor

`C27Core.lean` line 40236

```lean
theorem short_critical_floor (hd : 2 ≤ d) (hω : 0 < ω) (hs : -1 < s) (hs' : s < 0)
    (hD : 0 < D) :
    Realizes d ω s D d (fun R => √(log (2+R))*R^(-(d:ℝ))) (fun _ => 1)
```

### C27.log_floor

`C27Core.lean` line 37334

```lean
theorem log_floor (hd : 2 ≤ d) (hω : 0 < ω) :
    ∃ D₀ : ℝ, 0 < D₀ ∧ ∀ D ≥ D₀, ∀ τ : ℝ, (d:ℝ) < 2*τ →
      Realizes d ω 0 D τ (fun R => max (R^(-τ)) (log (2+R)/R^d))
        (fun R => max 1 (R*(log (2+R)/R^d)))
```

### C27.critical_transport

`C27Core.lean` line 21988

```lean
theorem critical_transport (hd : 1 ≤ d) (hω : 0 < ω) (hD : 0 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ} {R : ℝ} {X : Fin N → V d},
      0 < N → 0 < R → (N:ℝ)=ω*R^d → Stable d R D X →
      Moves R (C * (R/log (2+R))) (nodes X) (surface d R ω) ∧
      wInfinity R (nodes X) (surface d R ω) ≤ ENNReal.ofReal (C * (R/log (2+R)))
```

### C27.unrestricted_transport

`C27Core.lean` line 22022

```lean
theorem unrestricted_transport (hω : 0 < ω) (hR : 0 < R) (hn : (N:ℝ)=ω*R^d)
    (hX : ∀ i, ‖X i‖=R) :
    Moves R (π/2*3*R) (nodes X) (surface d R ω) ∧
    wInfinity R (nodes X) (surface d R ω) ≤ ENNReal.ofReal (π/2*3*R)
```

### C27.transport

`C27Core.lean` line 16964

```lean
theorem transport (hd : 2 ≤ d) (hω : 0 < ω) (hs : -2 < s) (hu : s < d) (hD : 0 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ} {R : ℝ} {X : Fin N → V d},
      2 ≤ N → 0 < R → (N:ℝ)=ω*R^d → Stable s R D X →
      Moves R (C * edgeRate (biasExp d s) R) (nodes X) (surface d R ω)
```

### C27.weak_discrepancy

`C27Core.lean` line 22114

```lean
theorem weak_discrepancy (hd : 1 ≤ d) (hs : (d:ℝ) < s) (hω : 0 < ω) (hD : 0 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ} {R : ℝ} {X : Fin N → V d},
      2 ≤ N → 0 < R → (N:ℝ) = ω*R^d → Stable s R D X →
      ∀ x, ‖x‖=R → ∀ T : ℝ, 2 ≤ T → T ≤ R →
      |((Finset.univ.filter (fun i => arc R x (X i) < T)).card:ℝ) -
        (surface d R ω).real (geoCap x R T)| ≤ C*T^d
```

### C27.negative_short_quadrature

`C27Core.lean` line 20968

```lean
theorem negative_short_quadrature (hd : 2≤d) (hω : 0<ω) (hs : -1<s)
    (hu : s<0) (hD : 0≤D) (ht : (d:ℝ)<2*τ) :
    QuadRate d ω s D τ (fun R => √(critLoss d τ R) * R^(-min τ (d:ℝ)))
```

### C27.negative_long_quadrature

`C27Core.lean` line 20958

```lean
theorem negative_long_quadrature (hd : 2≤d) (hω : 0<ω) (hs : -2<s)
    (hu : s≤ -1) (hD : 0≤D) (ht : (d:ℝ)<2*τ) :
    QuadRate d ω s D τ (fun R => R^(-min τ ((d:ℝ)-s-1)))
```

### C27.critical_quadrature

`C27Core.lean` line 21592

```lean
theorem critical_quadrature (hd : 2≤d) (hω : 0<ω) (hD : 0≤D)
    (ht : (d:ℝ)<2*τ) :
    QuadRate d ω d D τ (fun R => 1/log (2+R))
```

### C27.constant_quadrature

`C27Core.lean` line 21451

```lean
theorem constant_quadrature (hd : 1≤d) (hω : 0<ω) (ht : (d:ℝ)<2*τ) (s D : ℝ) :
    QuadRate d ω s D τ (fun _ => 1)
```

### C27.positive_floor

`C27Core.lean` line 25174

```lean
theorem positive_floor (hd : 2 ≤ d) (hω : 0 < ω) (hs : 0 < s) (hD : 0 < D)
    (ht : (d:ℝ)<2*τ) :
    Realizes d ω s D τ (fun R => max (R^(-τ)) (1/price d s R))
      (fun R => max 1 (R*(1/price d s R)))
```

### C27.negative_long_floor

`C27Core.lean` line 25607

```lean
theorem negative_long_floor (hd : 2 ≤ d) (hω : 0 < ω) (hs : -2 < s) (hs' : s < -1)
    (hD : 0 < D) (ht : (d:ℝ)<2*τ) :
    Realizes d ω s D τ (fun R => max (R^(-τ)) (negRate d s R))
      (fun R => max 1 (R*negRate d s R))
```

### C27.universal_floor

`C27Core.lean` line 25614

```lean
theorem universal_floor (hd : 2 ≤ d) (hω : 0 < ω) (hs : -2 < s)
    (hD : 0 ≤ D) (ht : (d:ℝ)<2*τ) :
    Realizes d ω s D τ (fun R => R^(-τ)) (fun _ => 1)
```

### C27.edge_floor

`C27Core.lean` line 27511

```lean
theorem edge_floor (hd : 2 ≤ d) (hω : 0 < ω) (hs : -2 < s) (hs' : s = -1)
    (hD : 0 < D) (ht : (d:ℝ)<2*τ) :
    Realizes d ω s D τ (fun R => max (R^(-τ)) (negRate d s R))
      (fun R => max 1 (R*negRate d s R))
```

### C27.large_cap_floor

`C27Core.lean` line 28465

```lean
theorem large_cap_floor (hd : 2 ≤ d) (hω : 0 < ω) (hs : (d:ℝ)-1<s)
    (hD : 0 < D) : CapFloor d ω s D (fun H => H^d/price d s H)
```

### C27.short_floor

`C27Core.lean` line 30631

```lean
theorem short_floor (hd : 2 ≤ d) (hω : 0 < ω) (hs : -1 < s) (hs' : s < 0)
    (hD : 0 < D) (ht : (d:ℝ)<2*τ) :
    Realizes d ω s D τ (fun R => max (R^(-τ)) (R^(-(d:ℝ))))
      (fun R => max 1 (R*R^(-(d:ℝ))))
```

### C27.critical_cap_floor

`C27Core.lean` line 35699

```lean
theorem critical_cap_floor (hd : 2 ≤ d) (hω : 0 < ω) (hD : 0 < D) :
    CapFloor d ω ((d:ℝ)-1) D (fun H => H^(d-1)*log (2+H))
```

### C27.cap_deviation

`C27Core.lean` line 17384

```lean
theorem cap_deviation (hd : 2 ≤ d) (hω : 0 < ω) (hs : -2 < s) (hu : s < d) (hD : 0 ≤ D) :
    ∃ A : ℝ, 0 < A ∧ ∀ {N : ℕ} {R : ℝ} {X : Fin N → V d},
      2 ≤ N → 0 < R → (N:ℝ)=ω*R^d → Stable s R D X →
      ∀ x, ‖x‖=R → ∀ T : ℝ, 1 ≤ T → T ≤ R →
      |((Finset.univ.filter (fun i => arc R x (X i) < T)).card:ℝ) -
        (surface d R ω).real (geoCap x R T)| ≤
        A*T^(d-1)*edgeRate (biasExp d s) T
```

## Theorem 11 · Quantitative truncation

### C27.Period.period_quantitative

`C27Core.lean` line 58629

```lean
theorem period_quantitative (hd : 2≤d) (hs : -2<s) :
    ∃ p C : ℝ, 0<p ∧ 1≤C ∧ ∀ T : ℝ, 2≤T → Rate d s T C p
```

## Theorem 14 · Spherical energy asymptotics

### C27.Transfer.subcritical

`C27Core.lean` line 72298

```lean
theorem subcritical (hd : 2≤d) (hs : 0<s) (hs' : s<d) :
    ∃ p C R₀ : ℝ, 0<p ∧ 0<C ∧ 1≤R₀ ∧
    ∀ (R : ℝ) {N : ℕ} {X : Fin N → V d}, R₀≤R → 2≤N →
      (N:ℝ)=omega d*R^d → Optimal s R X → ∀ x : V d, ‖x‖=R →
      |perMass s X-(continuousPower s R x/factor s+ground d s-1/(d-s)-1/s)|≤C*R^(-p)
```

### C27.Transfer.critical

`C27Core.lean` line 72327

```lean
theorem critical (hd : 2≤d) :
    ∃ p C R₀ : ℝ, 0<p ∧ 0<C ∧ 1≤R₀ ∧
    ∀ (R : ℝ) {N : ℕ} {X : Fin N → V d}, R₀≤R → 2≤N →
      (N:ℝ)=omega d*R^d → Optimal d R X →
      |perMass d X-(Real.log R+damping d 0+ground d d-1/d)|≤C*R^(-p)
```

### C27.Transfer.supercritical

`C27Core.lean` line 67527

```lean
theorem supercritical (hd : 2≤d) (hs : (d:ℝ)<s) :
    ∃ p C R₀ : ℝ, 0<p ∧ 0<C ∧ 1≤R₀ ∧
      ∀ (R : ℝ) {N : ℕ} {X : Fin N → V d}, R₀≤R → 2≤N →
      (N:ℝ)=omega d*R^d → Optimal s R X →
      |perMass s X-(ground d s+1/(s-d)-1/s)|≤C*R^(-p)
```

### C27.Transfer.critical_unit

`C27Core.lean` line 67709

```lean
theorem critical_unit (hd : 2≤d) :
    ∃ p C R₀ : ℝ, 0<p ∧ 0<C ∧ 1≤R₀ ∧
      ∀ (R : ℝ) {N : ℕ} {X : Fin N → V d}, R₀≤R → 2≤N →
      (N:ℝ)=omega d*R^d → Optimal d 1 X →
      |ordered d X/(N:ℝ)^2-criticalUnit d N|≤C*R^(-p)
```

### C27.Transfer.convergence

`C27Core.lean` line 72289

```lean
theorem convergence (hd : 2≤d) (ha : -2<a) (b : ℝ)
    (hτ : (d:ℝ)<2*τ) :
    ∃ p q C D R₀ : ℝ, 0<p ∧ 0<q ∧ 0<C ∧ 0<D ∧ 1≤R₀ ∧
      ∀ (R s : ℝ) {N : ℕ} {Y : Fin N → V d}, R₀≤R → a≤ s → s≤b → 2≤N →
      (N:ℝ)=omega d*R^d → Optimal s 1 Y →
      wInfinity 1 ((N:ℝ≥0∞)⁻¹ • nodes Y) (unitSurf d)≤ENNReal.ofReal (C*R^(-p)) ∧
      spectralError τ Y≤D*R^(-q) ∧ QuadBound τ Y (spectralError τ Y)
```

## Theorem 15 · Uniform periodic approximation

### C27.Period.period_signed_uniform

`C27Core.lean` line 58606

```lean
theorem period_signed_uniform (hd : 2≤d) (ha : -2<a) (hb : b<d) :
    ∃ η p C : ℝ, 0<η ∧ 0<p ∧ 1≤C ∧ ∀ s : ℝ, a≤ s → s≤b → ∀ T : ℝ, 2≤T →
      (0≤ground d s-trunc d s T ∧ ground d s-trunc d s T≤C*T^(-p)) ∧
      ∃ (Z : Pattern d) (B : ℝ), Z.Admissible ∧ Z.cubic B ∧
        T^(1+η) ≤ C*B ∧ B ≤ C*T^(1+η) ∧ Z.cost s ≤ ground d s + C*T^(-p)
```

## Theorem 16 · Signed and logarithmic kernels

### C27.Transfer.signed_sphere

`C27Core.lean` line 72305

```lean
theorem signed_sphere (hd : 2≤d) (ha : -2<a) (hb : b<d) :
    ∃ p C R₀ : ℝ, 0<p ∧ 0<C ∧ 1≤R₀ ∧
    ∀ (R s : ℝ) {N : ℕ} {X : Fin N → V d}, R₀≤R → a≤ s → s≤b → 2≤N →
      (N:ℝ)=omega d*R^d → Optimal s R X → ∀ x : V d, ‖x‖=R →
      |off X (psi s)/(N:ℝ)-reference s R x-correction d s|≤C*R^(-p)
```

### C27.Transfer.signed_unit

`C27Core.lean` line 72312

```lean
theorem signed_unit (hd : 2≤d) (ha : -2<a) (hb : b<d) :
    ∃ p C R₀ : ℝ, 0<p ∧ 0<C ∧ 1≤R₀ ∧
    ∀ (R s : ℝ) {N : ℕ} {X : Fin N → V d}, R₀≤R → a≤ s → s≤b → 2≤N →
      (N:ℝ)=omega d*R^d → Optimal s 1 X →
      |off X (psi s)-(N^2*unitReference d s-N*transition R s+N*R^s*correction d s)|≤
        C*N*R^(s-p)
```

### C27.Transfer.signed_minimum

`C27Core.lean` line 72338

```lean
theorem signed_minimum (hd : 2≤d) (ha : -2<a) (hb : b<d) :
    ∃ p C R₀ : ℝ, 0<p ∧ 0<C ∧ 1≤R₀ ∧
    ∀ (R s : ℝ) (N : ℕ), R₀≤R → a≤ s → s≤b → 2≤N →
      (N:ℝ)=omega d*R^d → ∃ X : Fin N → V d, Optimal s 1 X ∧
        (∀ Y : Fin N → V d, Admissible s 1 Y → off X (psi s)≤off Y (psi s)) ∧
        |off X (psi s)-(N^2*unitReference d s-N*transition R s+N*R^s*correction d s)|≤
          C*N*R^(s-p)
```

### C27.Transfer.negative_max

`C27Core.lean` line 67886

```lean
theorem negative_max (hs : s<0) (hx : Optimal s R X)
    {Y : Fin N → V d} (hy : ∀ i, ‖Y i‖=R) : ordered s Y≤ordered s X
```

## Theorem 17 · Regularity of the periodic constant

### C27.Period.ground_support

`C27Core.lean` line 61536

```lean
theorem ground_support (hd : 2≤d) (ha : -2<a) (b : ℝ) :
    UniformSupport (ground d) a b
```

### C27.Period.ground_semiconcave

`C27Core.lean` line 61553

```lean
theorem ground_semiconcave (hd : 2≤d) (ha : -2<a) (b : ℝ) :
    Semi (ground d) a b
```

### C27.Period.ground_lipschitz

`C27Core.lean` line 61558

```lean
theorem ground_lipschitz (hd : 2≤d) (ha : -2<a) (b : ℝ) :
    ∃ L, LipschitzOnWith L (ground d) (Icc a b)
```

### C27.Period.ground_sides

`C27Core.lean` line 61563

```lean
theorem ground_sides (hd : 2≤d) (hs : -2<s) :
    DifferentiableWithinAt ℝ (ground d) (Iio s) s ∧
    DifferentiableWithinAt ℝ (ground d) (Ioi s) s
```

### C27.Period.ground_countable

`C27Core.lean` line 61569

```lean
theorem ground_countable (hd : 2≤d) :
    Set.Countable {s : ℝ | -2<s ∧ ¬ DifferentiableAt ℝ (ground d) s}
```

## Theorem 18 · Critical transition

### C27.Transfer.critical_window

`C27Core.lean` line 67499

```lean
theorem critical_window (hd : 2≤d) :
    ∃ p C R₀ : ℝ, 0<p ∧ 0<C ∧ 1≤R₀ ∧
      ∀ (R s : ℝ) {N : ℕ} {X : Fin N → V d}, R₀≤R → |s-d|≤(TransferScale.power d:ℝ)⁻¹ → 2≤N →
      (N:ℝ)=omega d*R^d → Optimal s R X →
      |perMass s X-massWindow d R s|≤C*R^(-p)
```

### C27.Transfer.critical_bridge

`C27Core.lean` line 67653

```lean
theorem critical_bridge (hd : 2≤d) (hM : 0≤M) :
    ∃ C R₀ : ℝ, 0<C ∧ 1<R₀ ∧
      ∀ (R z : ℝ) {N : ℕ} {X : Fin N → V d}, R₀≤R → |z|≤M → 2≤N →
      (N:ℝ)=omega d*R^d → Optimal (d-z/Real.log R) R X →
      |perMass (d-z/Real.log R) X-bridge d R z|≤C/Real.log R
```

### C27.Transfer.window_unit_sup

`C27Core.lean` line 67752

```lean
theorem window_unit_sup (hd : 2≤d) :
    ∃ ε p C R₀ : ℝ, 0<ε ∧ 0<p ∧ 0<C ∧ 1≤R₀ ∧
      ∀ (R s : ℝ) {N : ℕ} {X : Fin N → V d}, R₀≤R → (d:ℝ)<s → s≤d+ε → 2≤N →
      (N:ℝ)=omega d*R^d → Optimal s 1 X →
      |ordered s X-(coeff d s*N*R^s+continuation d s*N^2)|≤C*N^2*R^(-p)
```

### C27.Transfer.coefficient_limit

`C27Core.lean` line 63858

```lean
theorem coefficient_limit (hd : 2≤d) :
    Tendsto (fun s : ℝ => continuation d s+coeff d s/omega d^(s/d))
      (𝓝[≠] (d:ℝ)) (𝓝 (criticalSecond d))
```
