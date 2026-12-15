import Proofs.QuicV2RISCV64Byte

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


structure Fields (g : Guest) (x : Nat) (m : RAMMachine) : Prop where
  wire : m.regs.get? .x9 = some g.wire
  out : m.regs.get? .x19 = some g.out
  first : m.regs.get? .x20 = some (BitVec.ofNat 64 x)

structure Copy (g : Guest) (x i : Nat) (m : RAMMachine) : Prop extends Fields g x m where
  safe : Safe g m
  pc : At g m (if i < clipped g.key then 80 else 102)
  src : m.regs.get? .x10 = some (cursor g.key)
  cap : m.regs.get? .x13 = some (count g.key)
  dst : m.regs.get? .x14 = some (slot g 112)
  idx : m.regs.get? .x15 = some (BitVec.ofNat 64 i)
  n : g.word m (slot g 120) = count g.key
  cur : g.word m (slot g 144) = cursor g.key
  staged : ∀ j < i, g.read m (slot g (112+j)) = octet g j

theorem countNat (k : Public) : (count k).toNat = clipped k := by
  unfold count clipped
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

variable {x i : Nat}

theorem iteration (h : Grants g) (f : Copy g x i m) (hi : i < clipped g.key) :
    ∃ t, Chain g m (copyRows g.key i) t ∧ Copy g x (i+1) t := by
  have pc := f.pc
  rw [if_pos hi] at pc
  have small : i < 8 := by unfold clipped at hi; omega
  have wire : g.key.first + i < g.n.toNat := by
    change i < min 8 (g.n.toNat-g.key.first) at hi
    omega
  let a := assign g m 84 .x16 (relativeAddress (cursor g.key) i)
  have ca : Chain g m [bare g.key 80] a := run80 h f.safe.toFrame pc f.src f.idx
  have fa : Safe g a := f.safe.assignAt _ _ _ (by decide) (by decide)
  let b := assign g a 88 .x16 ((octet g i).zeroExtend 64)
  have cb : Chain g a [rd g.key 84 (relativeAddress (cursor g.key) i) 1] b :=
    run84 h fa.toFrame (read_put _ _ _) i wire ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _))
  have fb : Safe g b := fa.assignAt _ _ _ (by decide) (by decide)
  let c := assign g b 92 .x17 (slot g (112 + i))
  have cc : Chain g b [bare g.key 88] c := by
    have dst : b.regs.get? .x14 = some (slot g 112) := by
      simp (disch := decide) only [b,a,assign,phase,read_put_other,f.dst]
    have idx : b.regs.get? .x15 = some (BitVec.ofNat 64 i) := by
      simp (disch := decide) only [b,a,assign,phase,read_put_other,f.idx]
    have e := run88 h fb.toFrame (read_put _ _ _) dst idx
    rw [show slot g 112 + BitVec.ofNat 64 i = slot g (112 + i) from along _ _ _] at e
    exact e
  have fc : Safe g c := fb.assignAt _ _ _ (by decide) (by decide)
  let d := put (stageByte g (phase g c 96) i) .PC (spot g 96)
  have cd : Chain g c [wr g.key 92 (cell g.key (112 + i)) 1] d := by
    apply run92 h fc.toFrame (read_put _ _ _) i small <;>
      simp (disch := decide) only [c,b,assign,phase,read_put_other,read_put]
  have fd : Safe g d := ((fc.phaseAt 96).stage h small).set _ _ (by decide) (by decide)
  let e := assign g d 98 .x15 (BitVec.ofNat 64 (i+1))
  have ce : Chain g d [bare g.key 96] e := by
    have idx : d.regs.get? .x15 = some (BitVec.ofNat 64 i) := by
      simp (disch := decide) only [d,stageByte,patchRAM,c,b,a,assign,phase,read_put_other,f.idx]
    unfold e
    rw [BitVec.ofNat_add]
    exact run96 h fd.toFrame (read_put _ _ _) idx
  have fe : Safe g e := fd.assignAt _ _ _ (by decide) (by decide)
  have idx : e.regs.get? .x15 = some (BitVec.ofNat 64 (i+1)) :=
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have cap : e.regs.get? .x13 = some (count g.key) := by
    simp (disch := decide) only [e,d,stageByte,patchRAM,c,b,a,assign,phase,read_put_other,f.cap]
  have ahead : (BitVec.ofNat 64 (i+1)).toNat = i+1 := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have branch : ∃ t, Chain g e [bare g.key 98] t ∧ Safe g t ∧
      At g t (if i+1 < clipped g.key then 80 else 102) ∧ t.mem = e.mem ∧
      ∀ r, r ≠ Register.PC → r ≠ Register.nextPC → t.regs.get? r = e.regs.get? r := by
    split
    · rename_i lt
      refine ⟨_,run98Taken h fe.toFrame (read_put _ _ _) idx cap (by rw [ahead,countNat]; exact lt),
        fe.hopTo _ _,read_put _ _ _,rfl,?_⟩
      intro r hp hn
      simp (disch := assumption) only [hop,go,phase,read_put_other]
    · rename_i lt
      refine ⟨_,run98Fall h fe.toFrame (read_put _ _ _) idx cap (by rw [ahead,countNat]; exact lt),
        fe.goTo _,read_put _ _ _,rfl,?_⟩
      intro r hp hn
      simp (disch := assumption) only [go,phase,read_put_other]
  obtain ⟨t,ct,ft,pt,mem,regs⟩ := branch
  have equal : ∀ p, g.word t p = g.word (stageByte g m i) p := by
    intro p
    apply wordSame
    intro j hj
    unfold Guest.read
    rw [mem]
    rfl
  refine ⟨t,ca.append (cb.append (cc.append (cd.append (ce.append ct)))),
    ⟨?_,?_,?_⟩,ft,pt,?_,(regs _ (by decide) (by decide)).trans cap,?_,
    (regs _ (by decide) (by decide)).trans idx,?_,?_,?_⟩
  · rw [regs _ (by decide) (by decide)]
    simp (disch := decide) only [e,d,stageByte,patchRAM,c,b,a,assign,phase,read_put_other,f.wire]
  · rw [regs _ (by decide) (by decide)]
    simp (disch := decide) only [e,d,stageByte,patchRAM,c,b,a,assign,phase,read_put_other,f.out]
  · rw [regs _ (by decide) (by decide)]
    simp (disch := decide) only [e,d,stageByte,patchRAM,c,b,a,assign,phase,read_put_other,f.first]
  · rw [regs _ (by decide) (by decide)]
    simp (disch := decide) only [e,d,stageByte,patchRAM,c,b,a,assign,phase,read_put_other,f.src]
  · rw [regs _ (by decide) (by decide)]
    simp (disch := decide) only [e,d,stageByte,patchRAM,c,b,a,assign,phase,read_put_other,f.dst]
  · rw [equal,wordAfter h (j := 15) small (by decide) (by decide)]
    exact f.n
  · rw [equal,wordAfter h (j := 18) small (by decide) (by decide)]
    exact f.cur
  · intro j hj
    have same : g.read t (slot g (112+j)) = g.read (stageByte g m i) (slot g (112+j)) := by
      unfold Guest.read
      rw [mem]
      rfl
    rw [same]
    by_cases eq : j = i
    · subst j; exact byteHere _ _ _
    · rw [byteOther h small (by omega) (by omega)]
      exact f.staged j (by omega)

theorem loop (h : Grants g) (f : Copy g x i m) (n : Nat) (endAt : i+n = clipped g.key) :
    ∃ t, Chain g m (copyEvents g.key i n) t ∧ Copy g x (clipped g.key) t := by
  induction n generalizing i m with
  | zero => exact ⟨m,.done _,by rw [← endAt]; exact f⟩
  | succ n ih =>
    obtain ⟨s,a,fs⟩ := iteration h f (by omega)
    obtain ⟨t,b,ft⟩ := ih fs (by omega)
    exact ⟨t,a.append b,ft⟩

end Quic.V2.RISCV64
