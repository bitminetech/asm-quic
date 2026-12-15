import Proofs.QuicDropSpaceRecordsRISCV64Config
import Proofs.QuicDropSpaceRecordsRISCV64InitialOps

noncomputable section
namespace Quic.DropSpaceRecords.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Vget (TraceEvent relativeAddress)
open Quic.Put24.Contract (Load)
open Registered (Public Input Loan Buffers Loaded Valid Mirrors Fits)
set_option maxRecDepth 50000
set_option maxHeartbeats 700000
set_option linter.unusedSimpArgs false

open Quic.CloseTimer.RISCV64 (wordRegs)
variable {g : Guest} {m t : RAMMachine}

open Registered (w wn offset conn position)
variable {d : Bytes} {i : Nat}

theorem getInput (h : Grants g) (f : Current g d m) :
    g.word m (g.a.b.request+0) = w g.a.q.connection ∧
    g.word m (g.a.b.request+8) = w g.a.q.space := by
  have ok := h.valid.request
  have eq : g.a.q = Request.mk g.a.q.connection g.a.q.space := rfl
  unfold DropSpaceRecords.decode at ok
  obtain ⟨a,b⟩ := Request.mk.inj (ok.trans eq)
  have extent := h.valid.layout.inputValid
  rw [h.valid.input] at extent
  rw [Guest.word,Guest.word,asWord,asWord]
  exact ⟨((f.input h).read extent (i := 0) (by change 0+8 ≤ 16;decide)).trans (congrArg w a),
    ((f.input h).read extent (i := 8) (by change 8+8 ≤ 16;decide)).trans (congrArg w b)⟩

theorem initialized (h : Grants g) :
    ∃ t, Chain g (saved g) (initRows g.key) t ∧ Ready g 0 g.a.data t := by
  let s := saved g
  have f := initial h
  have atPC : At g s 28 := (save_chain_equal _ _ _ _ _ h.initialSave).2.1
  have src : s.regs.get? .x10 = some g.out :=
    (savedRegs g _ (by decide) (by decide) (by decide)).trans h.src
  have ip : s.regs.get? .x11 = some g.a.b.request :=
    (savedRegs g _ (by decide) (by decide) (by decide)).trans h.request
  have align := h.valid.layout.inputAligned
  rw [h.valid.input] at align
  change g.a.b.request.toNat % 8 = 0 at align
  have plus : (g.a.b.request+8).toNat%8 = 0 := by
    simp only [BitVec.toNat_add]
    change (g.a.b.request.toNat+8)%2^64%8 = 0
    omega
  let a := assign g s 30 .x25 g.out
  have p := run28 h f.toFrame atPC src
  have fa : Current g g.a.data a := f.assignAt _ _ _ (by decide) (by decide)
  have srcA : a.regs.get? .x11 = some g.a.b.request := by
    simp (disch := decide) only [a,assign,phase,read_put_other,ip]
  have plus0 : g.a.b.request+0 = g.a.b.request := BitVec.add_zero _
  have q := run30 h fa.toFrame (read_put _ _ _) srcA
    ⟨rfl,.inr (.inl (BitVec.add_zero _))⟩ (by rw [plus0];exact align)
  rw [(getInput h fa).1,plus0] at q
  let b := assign g a 32 .x9 (w g.a.q.connection)
  have fb : Current g g.a.data b := fa.assignAt _ _ _ (by decide) (by decide)
  have i9 : b.regs.get? .x9 = some (w g.a.q.connection) := by
    simp (disch := decide) only [b,assign,read_put_other,read_put]
  have i25 : b.regs.get? .x25 = some g.out := by
    simp (disch := decide) only [b,a,assign,phase,read_put_other,read_put]
  have r := run32 h fb.toFrame (read_put _ _ _) i9 i25
  have base : w g.a.q.connection + g.out = connection g.key := by rw [BitVec.add_comm];rfl
  rw [base] at r
  let c := assign g b 34 .x9 (connection g.key)
  have fc : Current g g.a.data c := fb.assignAt _ _ _ (by decide) (by decide)
  have srcC : c.regs.get? .x11 = some g.a.b.request := by
    simp (disch := decide) only [c,b,assign,phase,read_put_other,srcA]
  have u := run34 h fc.toFrame (read_put _ _ _) srcC ⟨rfl,.inr (.inr rfl)⟩ plus
  rw [(getInput h fc).2] at u
  let e := assign g c 38 .x18 (w g.a.q.space)
  have fe : Current g g.a.data e := fc.assignAt _ _ _ (by decide) (by decide)
  let t := assign g e 40 .x19 0
  have v := run38 h fe.toFrame (read_put _ _ _)
  have ft : Current g g.a.data t := fe.assignAt _ _ _ (by decide) (by decide)
  refine ⟨t,p.append (q.append (r.append (u.append v))),⟨⟨⟨ft,?_,?_,?_⟩,?_⟩,read_put _ _ _⟩⟩
  all_goals simp (disch := decide) only [t,e,c,assign,phase,read_put_other,read_put,i25] <;> rfl


end Quic.DropSpaceRecords.RISCV64
