import Proofs.QuicV2RISCV64Loop
import Proofs.QuicV2RISCV64Start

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


def enter (g : Guest) (m : RAMMachine) (i : Nat) :=
  put (put (put (phase g m i) .nextPC g.leaf) .x1 (spot g i)) .PC g.leaf

theorem Safe.enterAt (f : Safe g m) (i : Nat) : Safe g (enter g m i) :=
  (((f.phaseAt i).set _ _ (by decide) (by decide)).set _ _ (by decide) (by decide)).set _ _ (by decide) (by decide)

structure Initial (g : Guest) (m : RAMMachine) : Prop where
  safe : Safe g m
  args : Leaf.Args g m g.wire g.count (spot g 44)
  wire : m.regs.get? .x9 = some g.wire
  last : m.regs.get? .x18 = some (g.wire+g.n)
  out : m.regs.get? .x19 = some g.out

theorem initial (h : Grants g) : ∃ m, Chain g (saved g) (beginRows g.key) m ∧ Initial g m := by
  let s := saved g
  have fs := safeStart h
  have pc : At g s 28 := (save_chain_equal _ _ _ _ _ h.initialSave).2.1
  have src := (savedRegs g .x10 (by decide) (by decide) (by decide)).trans h.src
  have size := (savedRegs g .x11 (by decide) (by decide) (by decide)).trans h.size
  have dest := (savedRegs g .x12 (by decide) (by decide) (by decide)).trans h.dest
  let a := assign g s 30 .x9 g.wire
  have ca := run28 h fs.toFrame pc src
  have fa : Safe g a := fs.assignAt _ _ _ (by decide) (by decide)
  let b := assign g a 34 .x18 g.n
  have cb := run30 h fa.toFrame (read_put _ _ _) (by
    simp (disch := decide) only [a,s,assign,phase,read_put_other,size])
  have fb : Safe g b := fa.assignAt _ _ _ (by decide) (by decide)
  let c := assign g b 36 .x18 (g.wire+g.n)
  have cc : Chain g b [bare g.key 34] c := by
    have p : b.regs.get? .x18 = some g.n := by
      simp (disch := decide) only [b,assign,read_put_other,read_put]
    have q : b.regs.get? .x9 = some g.wire := by
      simp (disch := decide) only [b,a,assign,phase,read_put_other,read_put]
    have step := run34 h fb.toFrame (read_put _ _ _) p q
    rw [BitVec.add_comm g.n] at step
    exact step
  have fc : Safe g c := fb.assignAt _ _ _ (by decide) (by decide)
  let d := assign g c 38 .x19 g.out
  have cd := run36 (x := g.out) h fc.toFrame (read_put _ _ _) (by
    simp (disch := decide) only [c,b,a,s,assign,phase,read_put_other,dest])
  have fd : Safe g d := fc.assignAt _ _ _ (by decide) (by decide)
  let e := assign g d 40 .x12 (slot g 128)
  have ce := run38 h fd.toFrame (read_put _ _ _) fd.sp
  have fe : Safe g e := fd.assignAt _ _ _ (by decide) (by decide)
  have ct := run40 h fe.toFrame (read_put _ _ _)
  let t := enter g e 44
  have ft : Safe g t := fe.enterAt 44
  refine ⟨t,ca.append (cb.append (cc.append (cd.append (ce.append ct)))),ft,
    Leaf.first h ft (read_put _ _ _) ?_ ?_ ?_ ?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [t,enter,e,d,c,b,a,s,assign,phase,read_put_other,read_put,src,size]

def suffix (g : Guest) := (g.input.drop g.key.first).take 8

structure Next (g : Guest) (x : Nat) (m : RAMMachine) : Prop extends Fields g x m where
  safe : Safe g m
  args : Leaf.Args g m (slot g 112) (slot g 120) (spot g 116)
  width : Quic.Vget.width (count g.key) (g.read m) (slot g 112) = g.key.second
  bytes : wireBytes (count g.key) (g.read m) (slot g 112) = suffix g
  n : g.word m (slot g 120) = count g.key
  cur : g.word m (slot g 144) = cursor g.key

theorem prepare {x : Nat} (h : Grants g) (f : Copy g x (clipped g.key) m)
    (more : g.key.first < g.n.toNat) : ∃ t, Chain g m (callRows g.key) t ∧ Next g x t := by
  have pc := f.pc
  rw [if_neg (Nat.lt_irrefl _)] at pc
  let a := assign g m 104 .x10 (slot g 112)
  have ca := run102 h f.safe.toFrame pc f.dst
  have fa : Safe g a := f.safe.assignAt _ _ _ (by decide) (by decide)
  let b := assign g a 108 .x11 (slot g 120)
  have cb : Chain g a [bare g.key 104] b := by
    have e := run104 (x := slot g 112) h fa.toFrame (read_put _ _ _) (by
      simp (disch := decide) only [a,assign,phase,read_put_other,f.dst])
    rw [show slot g 112 + 8 = slot g 120 from along g.fp 112 8] at e
    exact e
  have fb : Safe g b := fa.assignAt _ _ _ (by decide) (by decide)
  let c := assign g b 112 .x12 (slot g 128)
  have cc : Chain g b [bare g.key 108] c := by
    have e := run108 (x := slot g 112) h fb.toFrame (read_put _ _ _) (by
      simp (disch := decide) only [b,a,assign,phase,read_put_other,f.dst])
    rw [show slot g 112 + 16 = slot g 128 from along g.fp 112 16] at e
    exact e
  have fc : Safe g c := fb.assignAt _ _ _ (by decide) (by decide)
  have ct := run112 h fc.toFrame (read_put _ _ _)
  let t := enter g c 116
  have ft : Safe g t := fc.enterAt _
  have n : g.word t (slot g 120) = count g.key := f.n
  have bytes : wireBytes (count g.key) (g.read t) (slot g 112) = suffix g := by
    apply Decode.staged_bytes (n := g.n) (f := g.read g.s) (a := g.wire) (k := g.key.first) (countNat _)
    intro i hi
    rw [countNat] at hi
    unfold slot
    rw [along]
    exact f.staged i hi
  have pos : 0 < clipped g.key := by
    change 0 < min 8 (g.n.toNat-g.key.first)
    omega
  have ne : count g.key ≠ 0 := fun e => by
    have q := countNat g.key
    rw [e] at q
    change 0 = _ at q
    omega
  have width : Quic.Vget.width (count g.key) (g.read t) (slot g 112) = g.key.second := by
    have b0 : g.read t (slot g 112) = g.read g.s (relativeAddress g.wire g.key.first) := f.staged 0 pos
    rw [Quic.Vget.width,if_neg ne,b0]
    exact (if_pos more).symm
  refine ⟨t,ca.append (cb.append (cc.append ct)),⟨?_,?_,?_⟩,ft,
    Leaf.second h (read_put _ _ _) ?_ ?_ ?_ ?_ (by rw [n,countNat]; exact Nat.min_le_left _ _),
    width,bytes,n,f.cur⟩
  all_goals simp (disch := decide) only [t,enter,c,b,a,assign,phase,read_put_other,read_put,f.wire,f.out,f.first]

end Quic.V2.RISCV64
