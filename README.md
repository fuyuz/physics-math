# physics-math

物理学を Lean 4 で定式化するプロジェクト。依存するのは [Mathlib](https://github.com/leanprover-community/mathlib4) だけで、他の物理ライブラリは使わない。

## ビルド

```sh
lake exe cache get   # Mathlib のビルド済みファイルを取得(初回のみ)
lake build
```

## 方針

- **物理法則は `axiom` にしない。** `structure` の構成要素か、定理の仮定として書く。どの結果がどの法則に依存するかが型に残り、ある理論の仮定が他の理論に影響しない。
- **`main` に `sorry` を置かない。** 警告をエラーにしているので、`sorry` があるとビルドが失敗する。未完成の証明はブランチに置く。
- **仮定が空でないことを示す。** 法則を `structure` にしたら、それを満たす具体例を少なくとも1つ作る。
- **定義に物理的な意味を書く。** Lean が保証するのは「仮定から結論が出ること」だけで、定義が物理を正しく表すかは人が確かめる。各ファイルの冒頭に、仮定、主な結果、参考文献を書く。

## ディレクトリ構成

`分野 / 理論 / テーマ.lean` の順に細かく分ける。

```
PhysicsMath/
└── ClassicalMechanics/            分野
    └── Newtonian/                 理論
        ├── ConservativeSystem.lean  質点と保存力
        ├── Motion.lean              運動の第二法則
        ├── Energy.lean              力学的エネルギー保存則
        └── Examples/                具体例
            └── FreeParticle.lean    自由粒子
```

- **1ファイル1テーマ。** 定義、法則、そこから導く結果、具体例は別のファイルにする。長くなったら同名のディレクトリを作って分割する。
- **名前空間はディレクトリに合わせる。** 例: `PhysicsMath.ClassicalMechanics.Newtonian`
- **具体例は各理論の `Examples/` に置く。**
- **空のディレクトリや中身のないファイルは作らない。** 書くときに作る。
- **`PhysicsMath.lean` には全ファイルの import を並べる。** `lake exe mk_all --lib PhysicsMath` で更新する。

### 分野の一覧(予定を含む)

| ディレクトリ | 内容 |
|---|---|
| `Mathematics/` | Mathlib にない数学の補題 |
| `Foundations/` | 単位と次元、時空 |
| `ClassicalMechanics/` | `Newtonian/`(着手済み)、`Lagrangian/`、`Hamiltonian/`、`RigidBody/` |
| `FluidDynamics/` | 流体力学 |
| `Electromagnetism/` | 電磁気学 |
| `Optics/` | 光学 |
| `Thermodynamics/` | 熱力学 |
| `StatisticalMechanics/` | 統計力学 |
| `Relativity/` | `Special/`、`General/` |
| `QuantumMechanics/` | 量子力学 |
| `QuantumFieldTheory/` | 場の量子論 |
| `ParticlePhysics/` | 素粒子 |
| `CondensedMatter/` | 物性 |
| `Cosmology/` | 宇宙論 |
