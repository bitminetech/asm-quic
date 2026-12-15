import Proofs.QuicDropSpaceRecordsRISCV64Config
import Proofs.QuicDropSpaceRecordsRISCV64Sub

noncomputable section
namespace Quic.DropSpaceRecords.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Vget (TraceEvent relativeAddress)
open Quic.Put24.Contract (Load)
open Registered (Public Input Loan Buffers Loaded Valid Mirrors Fits)
set_option maxRecDepth 50000
set_option maxHeartbeats 3200000
set_option linter.unusedSimpArgs false

open Quic.CloseTimer.RISCV64 (wordRegs)
variable {g : Guest} {m t : RAMMachine}

open Registered (w wn offset conn position)
variable {d : Bytes} {i : Nat}

theorem storeResult (h : Grants g) (f : Loop g (i+1) d m) (pc : At g m 154)
    {n : Nat} (x : m.regs.get? .x28 = some (w n)) (small : n < 2^64) :
    ∃ t, Chain g m (storeRows g.key) t ∧ Ready g (i+1) (writeWord d (flight g.a.q) n) t := by
  let a := assign g m 158 .x31 (connection g.key+2047)
  have p := run154 h f.toFrame pc f.base
  have fa : Current g d a := f.assignAt _ _ _ (by decide) (by decide)
  have base : a.regs.get? .x31 = some (connection g.key+2047) := by
    simp (disch := decide) only [a,assign,read_put_other,read_put]
  have val : a.regs.get? .x28 = some (w n) := by
    simp (disch := decide) only [a,assign,phase,read_put_other,x]
  have off : connection g.key+2047+177 = connection g.key+2224 := by simp [BitVec.add_assoc]
  obtain ⟨perm,align⟩ := h.header (j := 2224) (by decide) (by decide)
  have q := run158 h fa.toFrame (read_put _ _ _) base val (by rw [off];exact perm) (by rw [off];exact align)
  have atFlight : connection g.key+2224 = outAt g (flight g.a.q) := Registered.add _ _ 2224
  rw [off] at q
  have room : flight g.a.q+8 ≤ g.extent := by
    have bound : g.a.q.connection+2520 ≤ g.extent := h.valid.room
    unfold flight;omega
  have al : flight g.a.q%8 = 0 := by
    have start : g.a.q.connection = 1480 + 2520*g.layout.connectionIndex := h.valid.layout.connectionOffset
    unfold flight;omega
  let b := put (writeState g (phase g a 162) (flight g.a.q) (w n)) .PC (spot g 162)
  have fb : Current g (writeWord d (flight g.a.q) n) b :=
    ((fa.set .nextPC (spot g 162) (by decide) (by decide)).update h room al small).set
      .PC (spot g 162) (by decide) (by decide)
  have r := run162Taken h fb.toFrame (read_put _ _ _)
  rw [atFlight] at q
  have path := p.append (q.append r)
  rw [storeRows,atFlight]
  refine ⟨_,path,⟨⟨⟨fb.hopTo 164 40,?_,?_,?_⟩,?_⟩,read_put _ _ _⟩⟩
  all_goals simp (disch := decide) only [hop,go,b,writeState,wordRegs,a,assign,phase,read_put_other,
    f.base,f.space,f.statePtr,f.idx]

theorem deduct (h : Grants g) (f : Loop g (i+1) d m) (pc : At g m 128)
    (row : Nat) (old : m.regs.get? .x20 = some (w row)) (small : row < 2^64)
    (paidOK : g.key.bytesInFlight - paid g.key i = readWord d (flight g.a.q)) :
    ∃ t, Chain g m (debit g.key i (packetSize row)) t ∧
      Ready g (i+1) (writeWord d (flight g.a.q) (readWord d (flight g.a.q) - packetSize row)) t := by
  obtain ⟨u,p,l,y,ip⟩ := subtract h f pc row old small
  have bound := readBound d (flight g.a.q)
  have clip := Registered.subMask bound (Registered.sizeBound row)
  have le : w (packetSize row) ≤ w (readWord d (flight g.a.q)) ↔
      ¬readWord d (flight g.a.q) < packetSize row := by
    rw [BitVec.le_def,wn (Registered.sizeBound _),wn bound];omega
  rw [debit,paidOK]
  by_cases lt : readWord d (flight g.a.q) < packetSize row
  · rw [if_pos lt] at ip ⊢
    rw [if_neg (fun a => le.mp a lt)] at clip
    have q := run152 h l.toFrame ip
    let z := assign g u 154 .x28 0
    have next : Loop g (i+1) d z := by
      refine ⟨⟨l.assignAt _ _ _ (by decide) (by decide),?_,?_,?_⟩,?_⟩
      all_goals simp (disch := decide) only [z,assign,phase,read_put_other,l.base,l.space,l.statePtr,l.idx]
    have val : z.regs.get? .x28 = some (w (readWord d (flight g.a.q) - packetSize row)) := by
      rw [← clip];simp (disch := decide) only [z,assign,read_put_other,read_put]
    obtain ⟨t,route,result⟩ := storeResult h next (read_put _ _ _) val (by omega)
    exact ⟨t,p.append (q.append route),result⟩
  · rw [if_neg lt] at ip ⊢
    rw [if_pos (le.mpr lt)] at clip
    obtain ⟨t,route,result⟩ := storeResult h l ip (y.trans (congrArg some clip)) (by omega)
    exact ⟨t,p.append ((Chain.done _).append route),result⟩


end Quic.DropSpaceRecords.RISCV64
