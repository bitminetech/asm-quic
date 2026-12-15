import Proofs.QuicV2RISCV64Calls
import Proofs.QuicV2RISCV64SetupOps

noncomputable section
namespace Quic.V2.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Vget (TraceEvent relativeAddress wireBytes)
open Quic.Put24.Contract (Load)
open Registered (Public)
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

open Quic.CloseTimer.RISCV64 (wordRegs)
variable {g : Guest} {m t : RAMMachine}


theorem endNat (h : Grants g) : (g.wire+g.n).toNat = g.wire.toNat+g.n.toNat :=
  (BitVec.toNat_add _ _).trans (Nat.mod_eq_of_lt h.owned.extent)

theorem cursorNat (h : Grants g) (good : g.key.first ≤ g.n.toNat) :
    (cursor g.key).toNat = g.wire.toNat+g.key.first :=
  offNat _ _ (by
    have extent : g.wire.toNat+g.n.toNat < 2^64 := h.owned.extent
    change g.wire.toNat + _ < 2^64
    omega)

def saveLocal (g : Guest) (m : RAMMachine) (fall i : Nat) (x : Address) :=
  put (store g (phase g m fall) i x) .PC (spot g fall)

theorem Safe.localWrite (f : Safe g m) (h : Grants g) (fall i : Nat) (x : Address)
    (lo : 13 ≤ i) (hi : i < 20) : Safe g (saveLocal g m fall i x) :=
  ((f.phaseAt fall).write h lo hi x).set _ _ (by decide) (by decide)

theorem cap (h : Grants g) (f : Safe g m) (pc : At g m 68)
    (size : m.regs.get? .x13 = some (g.wire+g.n-cursor g.key))
    (maxVal : m.regs.get? .x14 = some 8) (more : g.key.first < g.n.toNat) :
    ∃ t, Chain g m ([bare g.key 68] ++ (if 8 < g.n.toNat-g.key.first then [bare g.key 72] else [])) t ∧
    Safe g t ∧ At g t 74 ∧ t.regs.get? .x13 = some (count g.key) ∧ t.mem = m.mem ∧
    ∀ r, r ≠ Register.PC → r ≠ Register.nextPC → r ≠ Register.x13 → t.regs.get? r = m.regs.get? r := by
  have e := endNat h
  have c := cursorNat h (by omega)
  have total : (g.wire+g.n-cursor g.key).toNat = g.n.toNat-g.key.first := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]
    omega
  by_cases large : 8 < g.n.toNat-g.key.first
  · rw [if_pos large]
    have skip := run68Fall h f.toFrame pc maxVal size (by rw [total]; change ¬ _ ≤ 8;omega)
    have u := f.goTo 72
    have next := run72 (x := 8) h u.toFrame (read_put _ _ _) (by
      simp (disch := decide) only [go,phase,read_put_other,maxVal])
    have capped : count g.key = 8 := BitVec.eq_of_toNat_eq (by
      rw [countNat]
      change min 8 (g.n.toNat-g.key.first) = 8
      omega)
    refine ⟨_,skip.append next,u.assignAt _ _ _ (by decide) (by decide),read_put _ _ _,?_,rfl,?_⟩
    · rw [capped]
      simp (disch := decide) only [assign,read_put_other,read_put]
    · intro r hp hn hr
      simp (disch := assumption) only [assign,go,phase,read_put_other]
  · rw [if_neg large,List.append_nil]
    have step := run68Taken h f.toFrame pc maxVal size (by rw [total]; change _ ≤ 8;omega)
    have capped : count g.key = g.wire+g.n-cursor g.key := BitVec.eq_of_toNat_eq (by
      rw [countNat,total]
      change min 8 (g.n.toNat-g.key.first) = _
      omega)
    refine ⟨_,step,f.hopTo _ _,read_put _ _ _,?_,rfl,?_⟩
    · simp (disch := decide) only [hop,go,phase,read_put_other,capped,size]
    · intro r hp hn _
      simp (disch := assumption) only [hop,go,phase,read_put_other]

theorem setup {x : Nat} (h : Grants g) (f : Safe g m) (pc : At g m 60) (fields : Fields g x m)
    (src : m.regs.get? .x10 = some (cursor g.key)) (last : m.regs.get? .x11 = some (g.wire+g.n))
    (more : g.key.first < g.n.toNat) :
    ∃ t, Chain g m (setupRows g.key) t ∧ Copy g x 0 t := by
  let a := saveLocal g m 62 18 (cursor g.key)
  have ca := run60 h f.toFrame pc src f.sp
  have fa : Safe g a := f.localWrite h 62 18 _ (by decide) (by decide)
  let b := assign g a 66 .x13 (g.wire+g.n-cursor g.key)
  have cb := run62 (x := g.wire+g.n) (y := cursor g.key) h fa.toFrame (read_put _ _ _)
    (by simp (disch := decide) only [a,saveLocal,store,wordRegs,phase,read_put_other,last])
    (by simp (disch := decide) only [a,saveLocal,store,wordRegs,phase,read_put_other,src])
  have fb : Safe g b := fa.assignAt _ _ _ (by decide) (by decide)
  let c := assign g b 68 .x14 8
  have cc := run66 h fb.toFrame (read_put _ _ _)
  have fc : Safe g c := fb.assignAt _ _ _ (by decide) (by decide)
  obtain ⟨d,cd,fd,pd,nd,mem,regs⟩ := cap h fc (read_put _ _ _)
    (by simp (disch := decide) only [c,b,assign,phase,read_put_other,read_put])
    (by simp (disch := decide) only [c,assign,read_put_other,read_put]) more
  let e := saveLocal g d 76 15 (count g.key)
  have ce := run74 h fd.toFrame pd nd fd.sp
  have fe : Safe g e := fd.localWrite h _ _ _ (by decide) (by decide)
  let u := assign g e 78 .x14 (slot g 112)
  have cu := run76 h fe.toFrame (read_put _ _ _) fe.sp
  have fu : Safe g u := fe.assignAt _ _ _ (by decide) (by decide)
  let t := assign g u 80 .x15 0
  have ct := run78 h fu.toFrame (read_put _ _ _)
  have ft : Safe g t := fu.assignAt _ _ _ (by decide) (by decide)
  have path : Chain g m (setupRows g.key) t := by
    have p := ca.append (cb.append (cc.append (cd.append (ce.append (cu.append ct)))))
    change Chain g m ([wr g.key 60 (cell g.key 144),bare g.key 62,bare g.key 66,bare g.key 68] ++
      (if 8 < g.n.toNat-g.key.first then [bare g.key 72] else []) ++
      [wr g.key 74 (cell g.key 120),bare g.key 76,bare g.key 78]) t
    split <;> split at p <;> first | exact p | contradiction
  have pos : 0 < clipped g.key := by
    change 0 < min 8 (g.n.toNat-g.key.first)
    omega
  have savedCur : g.word d (slot g 144) = cursor g.key := by
    have eq : g.word d (slot g 144) = g.word c (slot g 144) := by
      apply wordSame
      intro j hj
      unfold Guest.read
      rw [mem]
    rw [eq]
    exact storeAt (m := m) h (i := 18) (by decide) _
  refine ⟨t,path,⟨?_,?_,?_⟩,ft,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp (disch := decide) only [t,u,e,assign,saveLocal,store,phase,wordRegs,read_put_other,read_put,nd]
    rw [regs _ (by decide) (by decide) (by decide)]
    simp (disch := decide) only [c,b,a,assign,saveLocal,store,phase,wordRegs,read_put_other,fields.wire]
  · simp (disch := decide) only [t,u,e,assign,saveLocal,store,phase,wordRegs,read_put_other,read_put,nd]
    rw [regs _ (by decide) (by decide) (by decide)]
    simp (disch := decide) only [c,b,a,assign,saveLocal,store,phase,wordRegs,read_put_other,fields.out]
  · simp (disch := decide) only [t,u,e,assign,saveLocal,store,phase,wordRegs,read_put_other,read_put,nd]
    rw [regs _ (by decide) (by decide) (by decide)]
    simp (disch := decide) only [c,b,a,assign,saveLocal,store,phase,wordRegs,read_put_other,fields.first]
  · rw [if_pos pos]; exact read_put _ _ _
  · simp (disch := decide) only [t,u,e,assign,saveLocal,store,phase,wordRegs,read_put_other,read_put,nd]
    rw [regs _ (by decide) (by decide) (by decide)]
    simp (disch := decide) only [c,b,a,assign,saveLocal,store,phase,wordRegs,read_put_other,src]
  · simp (disch := decide) only [t,u,e,assign,saveLocal,store,phase,wordRegs,read_put_other,read_put,nd]
    <;> rfl
  · simp (disch := decide) only [t,u,e,assign,saveLocal,store,phase,wordRegs,read_put_other,read_put,nd]
    <;> rfl
  · simp (disch := decide) only [t,u,e,assign,saveLocal,store,phase,wordRegs,read_put_other,read_put,nd]
    <;> rfl
  · exact storeAt (m := d) h (i := 15) (by decide) _
  · exact (storeOther (m := d) h (i := 15) (j := 18) (by decide) (by decide) (by decide) _).trans savedCur
  · intro j hj;omega

end Quic.V2.RISCV64
