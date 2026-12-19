import Proofs.QuicCryptoOutARM64Gate
import Proofs.QuicCryptoOutWords

namespace Quic.CryptoOut.ARM64

open Arm64
open Quic.Baseline Quic.CryptoOut.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 450000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

def transcriptLog (p : Buffers) (transcript : Nat) : List Event :=
  [⟨p.entry + 56, 4, []⟩,
   ⟨p.entry + 60, 4, []⟩,
   ⟨p.entry + 64, 4, [(.read, p.state + BitVec.ofNat 64 transcript,8)]⟩,
   ⟨p.entry + 68, 4, []⟩,
   ⟨p.entry + 72, 4, []⟩]

theorem transcriptGate (e : Loaded load a) (c : Active a s 56)
    (fits : a.x.request.count ≤ 4080) :
    ∃ z, Runs a (transcriptLog a.b a.x.request.transcript) s z ∧
      Active a z (if 7440 - a.x.request.count < a.x.used then 244 else 76) := by
  have ctrl := e.input.control e.geometry (c.view.inputs e.geometry e.input).1
  have w : Word os.profile a.b (bytes s.mem) (a.b.state + BitVec.ofNat 64 a.x.request.transcript) (BitVec.ofNat 64 a.x.used) := by
    exact ctrl.1
  have small : a.x.used < 2^64 := Quic.StreamDropRx.readLE_bound _ _ 8
  have sub : (7440 - BitVec.ofNat 64 a.x.request.count : Address).toNat = 7440 - a.x.request.count := by
    have b : (7440 : Address).toNat = 7440 := rfl
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def,b,BitVec.toNat_ofNat];omega),
      BitVec.toNat_ofNat,Nat.mod_eq_of_lt (count_lt e),b]
  have p := c.here
  have val : s.mem.read64 (a.b.state + BitVec.ofNat 64 a.x.request.transcript) = BitVec.ofNat 64 a.x.used := (read_word _ _ w.fit).trans w.value
  let u15 := opd283a209 s
  have r14 := site14 e p
  have p15 : At a u15 60 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u16 := opcb170129 u15
  have r15 := site15 e p15
  have p16 : At a u16 64 := by
    refine ⟨?_,p15.live,p15.frame⟩
    change u15.pc + 4 = _
    rw [p15.pc,BitVec.add_assoc]
    rfl
  let u17 := opf940028a u16
  have r16 := site16 e p16 (by change s.mem.canRead (reg s 20) 8 = true;rw [c.tls];exact p.frame.read e _ _ w.scope)
  have p17 : At a u17 68 := by
    refine ⟨?_,p16.live,p16.frame⟩
    change u16.pc + 4 = _
    rw [p16.pc,BitVec.add_assoc]
    rfl
  let u18 := opeb09015f u17
  have r17 := site17 e p17
  have p18 : At a u18 72 := by
    refine ⟨?_,p17.live,p17.frame⟩
    change u17.pc + 4 = _
    rw [p17.pc,BitVec.add_assoc]
    rfl
  have run := r14.append (r15.append (r16.append (r17)))
  have base : reg u16 20 = a.b.state + BitVec.ofNat 64 a.x.request.transcript := c.tls
  simp only [observe,base,List.cons_append,List.nil_append] at run
  have r := site18 e p18
  have cond : ConditionHolds .HI u18.pstate = decide (7440 - a.x.request.count < a.x.used) := by
    change ConditionHolds .HI (AddWithCarry64 (s.mem.read64 (reg s 20)) (~~~(7440 - reg s 23)) true).2 = _
    rw [unsignedHi,c.count,c.tls,val]
    rw [sub,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]
  let dest := a.b.entry + BitVec.ofNat 64 (if 7440 - a.x.request.count < a.x.used then 244 else 76)
  let z := {u18 with pc := dest}
  have jump : op54000568 u18 = z := by
    unfold op54000568 z dest
    rw [cond,p18.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · rw [BitVec.add_assoc];rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at r
  have x : Runs a (transcriptLog a.b a.x.request.transcript) s z := run.append r
  have finish (pc : Nat) : Active a {u18 with pc := a.b.entry + BitVec.ofNat 64 pc} pc :=
    ⟨⟨⟨rfl,p18.live,p18.frame⟩,c.sp,c.bank,c.vector,c.thread,c.fpsr,
      c.reserved,c.x25,c.x26,c.x27,c.x28⟩,c.view,c.state,c.msg,c.slot,c.tls,c.count⟩
  exact ⟨z,x,finish _⟩

def queueLog (p : Buffers) (slot : Nat) : List Event :=
  [⟨p.entry + 132, 4, []⟩,
   ⟨p.entry + 136, 4, []⟩,
   ⟨p.entry + 140, 4, [(.read, p.state + BitVec.ofNat 64 slot+8,8)]⟩,
   ⟨p.entry + 144, 4, []⟩,
   ⟨p.entry + 148, 4, []⟩]

theorem queueGate (e : Loaded load a) (c : Active a s 132)
    (fits : a.x.request.count ≤ 4080) (present : a.x.payload ≠ 0) :
    ∃ z, Runs a (queueLog a.b a.x.request.slot) s z ∧
      Active a z (if 4080 - a.x.request.count < a.x.queued then 244 else 152) := by
  have ctrl := e.input.control e.geometry (c.view.inputs e.geometry e.input).1
  have w : Word os.profile a.b (bytes s.mem) (a.b.state + BitVec.ofNat 64 a.x.request.slot+8) (BitVec.ofNat 64 a.x.queued) := by
    rw [Input.queued,if_neg present];exact ctrl.2.2
  have small : a.x.queued < 2^64 := by
    rw [Input.queued,if_neg present];exact Quic.StreamDropRx.readLE_bound _ _ 8
  have sub : (4080 - BitVec.ofNat 64 a.x.request.count : Address).toNat = 4080 - a.x.request.count := by
    have b : (4080 : Address).toNat = 4080 := rfl
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def,b,BitVec.toNat_ofNat];omega),
      BitVec.toNat_ofNat,Nat.mod_eq_of_lt (count_lt e),b]
  have p := c.here
  have val : s.mem.read64 (a.b.state + BitVec.ofNat 64 a.x.request.slot+8) = BitVec.ofNat 64 a.x.queued := (read_word _ _ w.fit).trans w.value
  let u34 := opd281fe09 s
  have r33 := site33 e p
  have p34 : At a u34 136 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u35 := opcb170129 u34
  have r34 := site34 e p34
  have p35 : At a u35 140 := by
    refine ⟨?_,p34.live,p34.frame⟩
    change u34.pc + 4 = _
    rw [p34.pc,BitVec.add_assoc]
    rfl
  let u36 := opf94006aa u35
  have r35 := site35 e p35 (by change s.mem.canRead (reg s 21+8) 8 = true;rw [c.slot];exact p.frame.read e _ _ w.scope)
  have p36 : At a u36 144 := by
    refine ⟨?_,p35.live,p35.frame⟩
    change u35.pc + 4 = _
    rw [p35.pc,BitVec.add_assoc]
    rfl
  let u37 := opeb09015f u36
  have r36 := site36 e p36
  have p37 : At a u37 148 := by
    refine ⟨?_,p36.live,p36.frame⟩
    change u36.pc + 4 = _
    rw [p36.pc,BitVec.add_assoc]
    rfl
  have run := r33.append (r34.append (r35.append (r36)))
  have base : reg u35 21 = a.b.state + BitVec.ofNat 64 a.x.request.slot := c.slot
  simp only [observe,base,List.cons_append,List.nil_append] at run
  have r := site37 e p37
  have cond : ConditionHolds .HI u37.pstate = decide (4080 - a.x.request.count < a.x.queued) := by
    change ConditionHolds .HI (AddWithCarry64 (s.mem.read64 (reg s 21+8)) (~~~(4080 - reg s 23)) true).2 = _
    rw [unsignedHi,c.count,c.slot,val]
    rw [sub,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]
  let dest := a.b.entry + BitVec.ofNat 64 (if 4080 - a.x.request.count < a.x.queued then 244 else 152)
  let z := {u37 with pc := dest}
  have jump : op54000308 u37 = z := by
    unfold op54000308 z dest
    rw [cond,p37.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · rw [BitVec.add_assoc];rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at r
  have x : Runs a (queueLog a.b a.x.request.slot) s z := run.append r
  have finish (pc : Nat) : Active a {u37 with pc := a.b.entry + BitVec.ofNat 64 pc} pc :=
    ⟨⟨⟨rfl,p37.live,p37.frame⟩,c.sp,c.bank,c.vector,c.thread,c.fpsr,
      c.reserved,c.x25,c.x26,c.x27,c.x28⟩,c.view,c.state,c.msg,c.slot,c.tls,c.count⟩
  exact ⟨z,x,finish _⟩


end Quic.CryptoOut.ARM64
