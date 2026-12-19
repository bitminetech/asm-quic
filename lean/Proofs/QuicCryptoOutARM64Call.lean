import Proofs.QuicCryptoOutARM64Allocate
import Proofs.QuicCryptoOutARM64Finish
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
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

open Quic.StreamFree.Registered (Child)

theorem call_target (e : Loaded load a) {edge : Edge} {target : Address}
    {callee : Load os.profile} (child : Child load callee target edge)
    (delta : Address) (eq : (linkMap os.profile).entry + delta = target) :
    (buffers a).entry + delta = callee.actualEntry := by
  have entry : (buffers a).entry = load.actualEntry := e.located.entry
  rw [entry,load.entryIdentity,e.incoming.1,callee.entryIdentity,child.1,child.2.2,← eq]
  ac_rfl

theorem alloc_target (e : Loaded load a) :
    (buffers a).entry + BitVec.ofNat 64 104 + (-21608) = (buffers a).alloc := by
  have h := call_target e e.link.alloc (-21504) (by cases os <;> decide +kernel)
  rw [BitVec.add_assoc]
  exact h.trans e.located.alloc.symm

theorem append_target (e : Loaded load a) :
    (buffers a).entry + BitVec.ofNat 64 172 + (-2300) = (buffers a).append := by
  have h := call_target e e.link.append (-2128) (by cases os <;> decide +kernel)
  rw [BitVec.add_assoc]
  exact h.trans e.located.append.symm

structure Bank (a : Invocation os) (m : Bytes) : Prop where
  spill : Spill (saveBase a.b) (saved a) m

structure Held (a : Invocation os) (s : State) : Prop where
  bank : Bank a (bytes s.mem)
  state : reg s 19 = a.b.state
  msg : reg s 22 = a.b.msg
  slot : reg s 21 = a.b.state + BitVec.ofNat 64 a.x.request.slot
  tls : reg s 20 = a.b.state + BitVec.ofNat 64 a.x.request.transcript
  count : reg s 23 = BitVec.ofNat 64 a.x.request.count
  vector : s.vregs = a.initial.vregs
  thread : s.tpidrEl0 = a.initial.tpidrEl0
  fpsr : s.fpsr = a.initial.fpsr
  reserved : s.regs.read 18 = a.initial.regs.read 18 ∧
    reg s 31 = reg a.initial 31
  x25 : reg s 25 = reg a.initial 25
  x26 : reg s 26 = reg a.initial 26
  x27 : reg s 27 = reg a.initial 27
  x28 : reg s 28 = reg a.initial 28


theorem Held.base {off : Nat} (c : Held a s) (pc : At a s off)
    (sp : s.sp = frameBase a.b) :
    Base a s off :=
  ⟨pc,sp,c.bank.spill,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28⟩

structure InCall (a : Invocation os) (s : State) : Prop where
  ready : AllocReady a s
  stage : Staged os.profile a.b (bytes s.mem) a.x.arena
  held : Held a s

end Quic.CryptoOut.ARM64
