import Expected.QuicAckFrameX86ABI
import Proofs.QuicAckFrameX86Ranges

namespace Quic.AckFrame.X86_64

open X86
open Quic.Baseline Quic.AckFrame.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000


open EthLib.Networking.Quic (Varint)
open Quic.HeapAlloc.Registered (offset_in)
variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : Cpu}
    {k : Fin 6} {v : Varint}


structure Epilogue (a : Invocation os) (m : Bytes) (s : Cpu) : Prop where
  frame : Framed a s
  view : bytes s.mem = m
  spill : Saved a (bytes s.mem)
  live : s.ms = none
  ambient : Quic.HeapFree.X86_64.ambient s = Quic.HeapFree.X86_64.ambient a.initial
  r14 : s.regs.r14 = a.initial.regs.r14
  r15 : s.regs.r15 = a.initial.regs.r15
  sp : s.regs.rsp = frameBase (buffers a)

variable {m : Bytes}

theorem Epilogue.atPC (c : Epilogue a m s) {off : Nat}
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 off) : At a s off :=
  ⟨pc,c.live,c.frame⟩



structure Done (code : Address) (a : Invocation os) (m : Bytes) (s : Cpu) : Prop where
  frame : Framed a s
  view : bytes s.mem = m
  pc : s.rip = (buffers a).ret
  status : s.regs.rax = code
  abi : restores a s

theorem restore_word (e : Loaded l a) (c : Epilogue a m s)
    (i : Nat) (hi : i < (saved a).length) (v : Address)
    (eq : v = saveBase (buffers a) + BitVec.ofNat 64 (8*i)) :
    s.mem.readSize .q v = (saved a)[i]! := by
  rw [eq]
  exact (read_word _ _ (subvalid e.geometry.stack ((save_cell e i hi).read))).trans (c.spill i hi)

theorem return_slot (e : Loaded l a) :
    inside (a.b.stack os.profile) a.b.sp 8 := by
  have h := e.geometry.stack_nat
  have lo := e.geometry.below
  have sz : os.profile.stack = 8 := by cases os <;> rfl
  unfold inside Buffers.stack
  dsimp only
  omega

theorem caller_return (e : Loaded l a) (f : Framed a s) :
    s.mem.readSize .q (buffers a).sp = (buffers a).ret := by
  have g := e.geometry
  refine Eq.trans (MemoryFrame.read64 f a.b.sp ?_) e.returning
  intro i hi hit
  have inRead := Quic.HeapAlloc.Registered.offset_in g.stack (return_slot e) hi
  rcases hit with answer | state | write
  · exact g.outputApart (r := a.b.stack os.profile) (by simp) _ answer inRead
  · exact g.stateApart (r := a.b.stack os.profile) (by simp) _ state inRead
  · have lt : (a.b.sp + BitVec.ofNat 64 i).toNat <
        (a.b.stackBase os.profile).toNat + writable os.profile := write.2
    have pos : (a.b.sp + BitVec.ofNat 64 i).toNat = a.b.sp.toNat+i :=
      Quic.HeapAlloc.Registered.offset_nat (r := ⟨a.b.sp,8⟩) (subvalid g.stack (return_slot e))
        (w := 1) hi (by decide)
    have lo := g.below
    rw [g.stack_nat] at lt
    omega

theorem restored {code : Address} {r : Cpu} (e : Loaded l a) (c : Epilogue a m s)
    (memory : r.mem = s.mem) (live : r.ms = s.ms)
    (pc : r.rip = (buffers a).ret) (status : r.regs.rax = code)
    (stack : r.regs.rsp = (buffers a).sp + 8)
    (env : Quic.HeapFree.X86_64.ambient r = Quic.HeapFree.X86_64.ambient s)
    (regs : ∀ j, Quic.HeapFree.X86_64.preserved j → r.regs.get j = a.initial.regs.get j) :
    Done code a m r := by
  have f : Framed a r := by unfold Framed; rw [memory]; exact c.frame
  exact ⟨f,by rw [memory]; exact c.view,pc,status,pc,by rw [e.stack];exact stack,live.trans c.live,regs,
    env.trans c.ambient⟩

end Quic.AckFrame.X86_64
