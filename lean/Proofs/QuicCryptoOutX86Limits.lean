import Proofs.QuicCryptoOutX86Gate
import Proofs.QuicCryptoOutWords

namespace Quic.CryptoOut.X86_64

open X86
open Quic.Baseline Quic.CryptoOut.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 700000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

theorem activeScratch {old : Nat} (c : Active a s old) (pc : Nat) (v : Address) (f : Flags) (df : f.df = s.flags.df) :
    Active a {s with regs := {s.regs with rcx := v}, flags := f, rip := a.b.entry + BitVec.ofNat 64 pc} pc :=
  by
  refine ⟨⟨⟨⟨rfl,c.here.live,c.here.frame⟩,c.sp,c.bank,?_,c.r14,c.r15⟩,c.view,c.state,c.msg,c.slot,c.tls,c.count⟩,c.savedCount⟩
  rw [← c.ambient]
  simp only [Quic.HeapFree.X86_64.ambient,df]

theorem sub_df (x y : Address) (f : Flags) : (Flags.sub .q x y f).df = f.df := rfl

def transcriptLog (p : Buffers) (transcript : Nat) : List Event :=
  [⟨p.entry + 50, 7, []⟩,
   ⟨p.entry + 57, 3, []⟩,
   ⟨p.entry + 60, 4, [(.read, p.state + BitVec.ofNat 64 transcript,8)]⟩,
   ⟨p.entry + 64, 6, []⟩]

theorem transcriptGate (e : Loaded load a) (c : Active a s 50)
    (fits : a.x.request.count ≤ 4080) :
    ∃ z, Runs a (transcriptLog a.b a.x.request.transcript) s z ∧
      Active a z (if 7440 - a.x.request.count < a.x.used then 240 else 70) := by
  have ctrl := e.input.control e.geometry (c.view.inputs e.geometry e.input).1
  have w : Word os.profile a.b (bytes s.mem) (a.b.state + BitVec.ofNat 64 a.x.request.transcript) (BitVec.ofNat 64 a.x.used) := by
    exact ctrl.1
  have small : a.x.used < 2^64 := Quic.StreamDropRx.readLE_bound _ _ 8
  have sub : (7440 - BitVec.ofNat 64 a.x.request.count : Address).toNat = 7440 - a.x.request.count := by
    have b : (7440 : Address).toNat = 7440 := rfl
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def,b,BitVec.toNat_ofNat];omega),
      BitVec.toNat_ofNat,Nat.mod_eq_of_lt (count_lt e),b]
  have p := c.here
  have val : s.mem.readSize .q (a.b.state + BitVec.ofNat 64 a.x.request.transcript) = BitVec.ofNat 64 a.x.used := (read_word _ _ w.fit).trans w.value
  let u16 := op48c7c1101d0000 s
  have r15 := site15 e p
  have p16 : At a u16 57 := by
    apply At.mk
    · dsimp only [u16,op48c7c1101d0000]
      rw [p.pc,BitVec.add_assoc];rfl
    · dsimp only [u16,op48c7c1101d0000]
      exact p.live
    · unfold Framed
      dsimp only [u16,op48c7c1101d0000]
      exact p.frame
  let u17 := op4829d1 u16
  have r16 := site16 e p16
  have p17 : At a u17 60 := by
    apply At.mk
    · dsimp only [u17,op4829d1]
      rw [p16.pc,BitVec.add_assoc];rfl
    · dsimp only [u17,op4829d1]
      exact p16.live
    · unfold Framed
      dsimp only [u17,op4829d1]
      exact p16.frame
  let u18 := op48394d00 u17
  have r17 := site17 e p17
  have p18 : At a u18 64 := by
    apply At.mk
    · dsimp only [u18,op48394d00]
      rw [p17.pc,BitVec.add_assoc];rfl
    · dsimp only [u18,op48394d00]
      exact p17.live
    · unfold Framed
      dsimp only [u18,op48394d00]
      exact p17.frame
  have run := r15.append (r16.append (r17))
  simp only [observe,p.pc,p16.pc,p17.pc,List.cons_append,List.nil_append] at run
  have base : u17.regs.rbp = a.b.state + BitVec.ofNat 64 a.x.request.transcript := c.tls
  simp only [Ea.addr,Ea.offset,Regs.get,Size.bytes,base,
    show ∀ x : Address, x + 0 = x from fun _ => BitVec.add_zero _,Bool.false_eq_true,if_false] at run
  have r := site18 e p18
  have cond : Cc.a.eval u18.flags = decide (7440 - a.x.request.count < a.x.used) := by
    dsimp only [u16,op48c7c1101d0000,u17,op4829d1,u18,op48394d00]
    rw [Value.trunc_q,unsignedHi,c.count,c.tls,val]
    rw [sub,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]
  let dest := a.b.entry + BitVec.ofNat 64 (if 7440 - a.x.request.count < a.x.used then 240 else 70)
  let z := {u18 with rip := dest}
  have jump : op0f87aa000000 u18 = z := by
    unfold op0f87aa000000 z dest
    rw [cond,p18.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · have eq : a.b.entry + 64#64 + 6 + 170 = a.b.entry + BitVec.ofNat 64 240 := by bv_omega
      rw [eq,Cpu.setRipChecked,canonicalSite e 240 (by decide)];rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at r
  simp only [observe,p18.pc] at r
  have x : Runs a (transcriptLog a.b a.x.request.transcript) s z := run.append r
  have finish (pc : Nat) : Active a {u18 with rip := a.b.entry + BitVec.ofNat 64 pc} pc := by
    dsimp only [u16,op48c7c1101d0000,u17,op4829d1,u18,op48394d00]
    exact activeScratch c _ _ _ ((sub_df _ _ _).trans (sub_df _ _ _))
  exact ⟨z,x,finish _⟩

def queueLog (p : Buffers) (slot : Nat) : List Event :=
  [⟨p.entry + 138, 7, []⟩,
   ⟨p.entry + 145, 3, []⟩,
   ⟨p.entry + 148, 5, [(.read, p.state + BitVec.ofNat 64 slot+8,8)]⟩,
   ⟨p.entry + 153, 2, []⟩]

theorem queueGate (e : Loaded load a) (c : Active a s 138)
    (fits : a.x.request.count ≤ 4080) (present : a.x.payload ≠ 0) :
    ∃ z, Runs a (queueLog a.b a.x.request.slot) s z ∧
      Active a z (if 4080 - a.x.request.count < a.x.queued then 240 else 155) := by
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
  have val : s.mem.readSize .q (a.b.state + BitVec.ofNat 64 a.x.request.slot+8) = BitVec.ofNat 64 a.x.queued := (read_word _ _ w.fit).trans w.value
  let u34 := op48c7c1f00f0000 s
  have r33 := site33 e p
  have p34 : At a u34 145 := by
    apply At.mk
    · dsimp only [u34,op48c7c1f00f0000]
      rw [p.pc,BitVec.add_assoc];rfl
    · dsimp only [u34,op48c7c1f00f0000]
      exact p.live
    · unfold Framed
      dsimp only [u34,op48c7c1f00f0000]
      exact p.frame
  let u35 := op4829d1 u34
  have r34 := site34 e p34
  have p35 : At a u35 148 := by
    apply At.mk
    · dsimp only [u35,op4829d1]
      rw [p34.pc,BitVec.add_assoc];rfl
    · dsimp only [u35,op4829d1]
      exact p34.live
    · unfold Framed
      dsimp only [u35,op4829d1]
      exact p34.frame
  let u36 := op49394c2408 u35
  have r35 := site35 e p35
  have p36 : At a u36 153 := by
    apply At.mk
    · dsimp only [u36,op49394c2408]
      rw [p35.pc,BitVec.add_assoc];rfl
    · dsimp only [u36,op49394c2408]
      exact p35.live
    · unfold Framed
      dsimp only [u36,op49394c2408]
      exact p35.frame
  have run := r33.append (r34.append (r35))
  simp only [observe,p.pc,p34.pc,p35.pc,List.cons_append,List.nil_append] at run
  have base : u35.regs.r12 = a.b.state + BitVec.ofNat 64 a.x.request.slot := c.slot
  simp only [Ea.addr,Ea.offset,Regs.get,Size.bytes,base,
    show ∀ x : Address, x + 0 = x from fun _ => BitVec.add_zero _,Bool.false_eq_true,if_false] at run
  have r := site36 e p36
  have cond : Cc.a.eval u36.flags = decide (4080 - a.x.request.count < a.x.queued) := by
    dsimp only [u34,op48c7c1f00f0000,u35,op4829d1,u36,op49394c2408]
    rw [Value.trunc_q,unsignedHi,c.count,c.slot,val]
    rw [sub,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]
  let dest := a.b.entry + BitVec.ofNat 64 (if 4080 - a.x.request.count < a.x.queued then 240 else 155)
  let z := {u36 with rip := dest}
  have jump : op7755 u36 = z := by
    unfold op7755 z dest
    rw [cond,p36.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · have eq : a.b.entry + 153#64 + 2 + 85 = a.b.entry + BitVec.ofNat 64 240 := by bv_omega
      rw [eq,Cpu.setRipChecked,canonicalSite e 240 (by decide)];rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at r
  simp only [observe,p36.pc] at r
  have x : Runs a (queueLog a.b a.x.request.slot) s z := run.append r
  have finish (pc : Nat) : Active a {u36 with rip := a.b.entry + BitVec.ofNat 64 pc} pc := by
    dsimp only [u34,op48c7c1f00f0000,u35,op4829d1,u36,op49394c2408]
    exact activeScratch c _ _ _ ((sub_df _ _ _).trans (sub_df _ _ _))
  exact ⟨z,x,finish _⟩


end Quic.CryptoOut.X86_64
