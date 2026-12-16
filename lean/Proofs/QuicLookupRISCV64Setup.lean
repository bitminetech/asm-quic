import Proofs.QuicLookupRISCV64Args

noncomputable section
namespace Quic.Lookup.RVBody
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Slot (TableKind)
open Quic.Slot.Registered (Obs Agrees Inputs)
open Quic.Baseline (Region)
open Quic.HeapAlloc.Registered (inside)
set_option maxRecDepth 28000
set_option maxHeartbeats 3000000
variable {k : TableKind} {s t : RAMMachine}

open Quic.StreamLoss.RVBody (executeBody Site)
variable {c : Call k}
open Quic.CloseTimer.RISCV64 (add_immediate run_store_word wordRegs jump_link)
open Quic.HeapFree.RISCV64 (mappedRead reg)
open Sail.ConcurrencyInterfaceV1.PreSail
set_option linter.unusedSimpArgs false

variable (c : Call k)
def beginning :=
  [ev k c.g.d.b 0,ev k c.g.d.b 2,ev k c.g.d.b 4,ev k c.g.d.b 6,ev k c.g.d.b 8] ++
  widths c ++ [ev k c.g.d.b (pos k 16),ev k c.g.d.b (pos k 18),ev k c.g.d.b (pos k 20),
    ev k c.g.d.b (pos k 24),ev k c.g.d.b (pos k 28)]

theorem setupRun : Route c c.g.s (beginning c) (launch c) ∧ Kept c (launch c) := by
  obtain ⟨a,h₁⟩ := startRun c (initial c)
  obtain ⟨b,h₂⟩ := saveRun c h₁
  obtain ⟨d,h₃⟩ := outArgRun c h₂
  obtain ⟨e,h₄⟩ := handleArgRun c h₃
  obtain ⟨f,h₅⟩ := stateArgRun c h₄
  obtain ⟨g,h₆⟩ := widthRun c h₅
  obtain ⟨i,h₇⟩ := spillRun c h₆
  obtain ⟨j,h₈⟩ := strideRun c h₇
  obtain ⟨l,h₉⟩ := countRun c h₈
  obtain ⟨m,h₁₀⟩ := tableRun c h₉
  obtain ⟨n,h₁₁⟩ := jumpRun c h₁₀
  exact ⟨((((a.append b).append d).append e).append f).append g |>.append
    ((((i.append j).append l).append m).append n),h₁₁⟩

theorem launched : Launched c (launch c) := by
  have stride : c.g.d.b.stride .linuxRV = c.g.d.b.low := by
    change c.g.d.b.low+0+0 = _;simp
  refine ⟨(setupRun c).2.st,read_put _ _ _,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  case refine_9 =>
    exact mappedWrite c (phase c (widthArg c) (pos k 18)) c.g.d.b.low c.g.d.v.stride (low c).1
  all_goals
    cases k <;> simp (disch := decide) only [launch,tableArg,countArg,strideArg,spill,widthArg,upper,
      stateArg,handleArg,outArg,saved,start,write,phase,setReg,wordRegs,read_put,read_put_other,
      ↓reduceIte,reduceCtorEq,stride]

theorem savedLink :
    mappedBytes (mapping c.g (launch c)) (c.g.d.b.low+8) 8 = c.g.d.b.ret := by
  let q := phase c (widthArg c) (pos k 18)
  refine (mappedOther c q c.g.d.b.low (c.g.d.b.low+8) c.g.d.v.stride (low c).1 ?_).trans ?_
  · intro i hi j hj bad
    unfold atByte at bad
    have eq : BitVec.ofNat 64 i = 8#64 + BitVec.ofNat 64 j := by bv_omega
    have val := congrArg BitVec.toNat eq
    simp only [BitVec.toNat_ofNat,BitVec.toNat_add] at val
    omega
  · cases k <;> exact mappedWrite c (phase c (start c) 4) (c.g.d.b.low+8) c.g.d.b.ret (high c).1

variable {t : RAMMachine} {es : List Obs}

theorem afterCall (h : Ran c (launch c) t es) :
    Kept c t ∧ mappedBytes (mapping c.g t) (c.g.d.b.low+8) 8 = c.g.d.b.ret ∧
      t.regs.get? .x2 = some c.g.d.b.low := by
  obtain ⟨_,_,mem,_,_,protectedRegs⟩ := h.effects
  let val := Slot.RISCV64.desired (mapping c.g (launch c)) (args c.g)
  change t.mem = (patchWord (launch c) (c.g.physical c.g.d.b.output) val).mem at mem
  have pre := (setupRun c).2
  have after := pre.patch _ val (dst c) (fun _ hi => .inl (c.g.d.outputByte hi))
  refine ⟨⟨?_,?_,?_,?_⟩,?_,(protectedRegs _ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)).trans (launched c).sp⟩
  · intro r no x y
    refine Eq.trans (protectedRegs r ?_ ?_ ?_ ?_ ?_ ?_ ?_) (pre.regs r no x y)
    all_goals intro eq;subst r;simp [scratch] at no
  · intro i hi;rw [mem];exact after.footprint i hi
  · intro i hi;rw [mem];exact after.outside i hi
  · intro i hi;rw [mem];exact after.retains i hi
  · have eq : mappedBytes (mapping c.g t) (c.g.d.b.low+8) 8 =
        mappedBytes (mapping c.g (patchWord (launch c) (c.g.physical c.g.d.b.output) val))
          (c.g.d.b.low+8) 8 := by
      apply viewEq
      intro j hj
      simp only [mapping,mappedRead,mem]
    refine eq.trans ((mappedOther c _ _ _ _ (dst c) ?_).trans (savedLink c))
    intro i hi j hj bad
    apply c.g.d.valid.writeSep.2.2 _ (c.g.d.outputByte hi)
    rw [bad]
    exact c.g.d.frameIn.sub (c.g.d.frameOffset (j := 8) (i := j) (by change 8 + j < 16;omega))

end Quic.Lookup.RVBody
