import Proofs.QuicRxLimitsX86_64Flags
import Proofs.QuicRecordSentAccounting
import Proofs.QuicRecordSentX86Calls

namespace Quic.RecordSent.X86_64

open X86
open Quic.Baseline Quic.RecordSent.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

def flightLog (p : Buffers) : List Event :=
  [⟨p.entry + 159, 7, []⟩,
   ⟨p.entry + 166, 2, []⟩]

theorem flightTest {m : Bytes} (e : Loaded load a) (c : Control a m s)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 159) (flags : s.regs.r13 = BitVec.ofNat 64 a.x.flags) :
    ∃ t, Runs a (flightLog a.b) s t ∧ Control a m t ∧
      t.rip = (buffers a).entry + BitVec.ofNat 64 (if a.x.inFlight then 168 else 188) ∧ t.regs.r13 = BitVec.ofNat 64 a.x.flags := by
  have p39 := c.atPC (off := 159) pc
  let u40 := op49f7c504000000 s
  have r39 := site39 e p39
  have p40 : At a u40 166 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.rip + 7 = _
    rw [p39.pc,BitVec.add_assoc]
    rfl
  have r40 := site40 e p40
  have bit : Cc.e.eval u40.flags = !a.x.inFlight := by
    change Cc.e.eval (Flags.logic .q (s.regs.r13 &&& 4) s.undefBit.1 s.flags) = _
    rw [flags,Quic.RxLimits.X86_64.logic_e,flight_mask e.input.valid]
  have canon : canonical ((buffers a).entry + 188) = true :=
    (e.executable _ ⟨_,by simp [Buffers.images],e.geometry.site (d := 188)
      (by rw [size os]; decide)⟩).2
  let v := {u40 with rip := (buffers a).entry + BitVec.ofNat 64 (if a.x.inFlight then 168 else 188)}
  refine ⟨v,?_,⟨c.frame,c.view,c.spill,c.live,c.ambient,c.reserved,c.sp,c.state,c.request,c.conn⟩,rfl,flags⟩
  have path := r39.append r40
  have eq : op7414 u40 = v := by
    unfold op7414 v
    rw [bit,p40.pc]
    have dst : (buffers a).entry + BitVec.ofNat 64 166 + 2 + 20 =
        (buffers a).entry + 188 := by bv_omega
    cases a.x.inFlight <;> simp only [Bool.not_true,Bool.not_false,Bool.false_eq_true,if_false,if_true,
      dst,Cpu.setRipChecked,canon] <;> try rw [BitVec.add_assoc]
    all_goals rfl
  rw [eq] at path
  simp only [observe,p39.pc,p40.pc,List.cons_append,List.nil_append] at path
  exact path

def elicitLog (p : Buffers) : List Event :=
  [⟨p.entry + 188, 7, []⟩,
   ⟨p.entry + 195, 2, []⟩]

theorem elicitTest {m : Bytes} (e : Loaded load a) (c : Control a m s)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 188) (flags : s.regs.r13 = BitVec.ofNat 64 a.x.flags) :
    ∃ t, Runs a (elicitLog a.b) s t ∧ Control a m t ∧
      t.rip = (buffers a).entry + BitVec.ofNat 64 (if a.x.eliciting then 197 else 263) ∧ t.regs.r13 = BitVec.ofNat 64 a.x.flags := by
  have p44 := c.atPC (off := 188) pc
  let u45 := op49f7c502000000 s
  have r44 := site44 e p44
  have p45 : At a u45 195 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.rip + 7 = _
    rw [p44.pc,BitVec.add_assoc]
    rfl
  have r45 := site45 e p45
  have bit : Cc.e.eval u45.flags = !a.x.eliciting := by
    change Cc.e.eval (Flags.logic .q (s.regs.r13 &&& 2) s.undefBit.1 s.flags) = _
    rw [flags,Quic.RxLimits.X86_64.logic_e,elicit_mask e.input.valid]
  have canon : canonical ((buffers a).entry + 263) = true :=
    (e.executable _ ⟨_,by simp [Buffers.images],e.geometry.site (d := 263)
      (by rw [size os]; decide)⟩).2
  let v := {u45 with rip := (buffers a).entry + BitVec.ofNat 64 (if a.x.eliciting then 197 else 263)}
  refine ⟨v,?_,⟨c.frame,c.view,c.spill,c.live,c.ambient,c.reserved,c.sp,c.state,c.request,c.conn⟩,rfl,flags⟩
  have path := r44.append r45
  have eq : op7442 u45 = v := by
    unfold op7442 v
    rw [bit,p45.pc]
    have dst : (buffers a).entry + BitVec.ofNat 64 195 + 2 + 66 =
        (buffers a).entry + 263 := by bv_omega
    cases a.x.eliciting <;> simp only [Bool.not_true,Bool.not_false,Bool.false_eq_true,if_false,if_true,
      dst,Cpu.setRipChecked,canon] <;> try rw [BitVec.add_assoc]
    all_goals rfl
  rw [eq] at path
  simp only [observe,p44.pc,p45.pc,List.cons_append,List.nil_append] at path
  exact path

end Quic.RecordSent.X86_64
