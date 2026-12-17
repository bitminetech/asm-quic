import Proofs.QuicStreamNewX86Push
import Proofs.QuicStreamNewProgress

namespace Quic.StreamNew.X86_64

open X86
open Quic.Baseline Quic.StreamNew.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

variable {m : Bytes}

structure Done (a : Invocation os) (m : Bytes) (s : Cpu) : Prop where
  frame : Framed a s
  view : View (buffers a) (bytes s.mem) m
  pc : s.rip = (buffers a).ret
  status : (machine os).status s = StreamNew.status a.input.layout (original a)
  abi : (machine os).abi a.caller a s

theorem restore_word (e : Loaded load a) (c : Control a m s)
    (i : Nat) (hi : i < (saved a).length) (v : Address)
    (eq : v = saveBase (buffers a) + BitVec.ofNat 64 (8*i)) :
    s.mem.readSize .q v = (saved a)[i]! := by
  rw [eq]
  exact (read_word _ _ (subvalid e.geometry.stackValid ((save_cell e i hi).read))).trans (c.spill i hi)

theorem caller_return (e : Loaded load a) (f : Framed a s) :
    s.mem.readSize .q (buffers a).sp = (buffers a).ret := by
  let p := buffers a
  have g : Geometry os.profile p := e.geometry
  have sz := sizes os p
  have stack : inside (p.stackRead os.profile) p.sp 8 := by
    have h := g.frameRead (d := 112) (w := 8) (by rw [sz.stack,sz.caller]; decide) (by decide)
    have eq : p.stackBase os.profile + BitVec.ofNat 64 112 = p.sp := by
      unfold Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq] at h
    exact h
  refine MemoryFrame.read64 f p.sp ?_
  intro i hi hit
  have inRead := Quic.HeapAlloc.Registered.offset_in g.stackValid stack hi
  rcases hit with state | write
  · exact g.stateApart _ List.mem_cons_self _ state inRead
  · have bound : p.sp.toNat + 8 ≤ 2^64 := subvalid g.stackValid stack
    have lo := g.stackNonWrapping
    have lt : (p.sp + BitVec.ofNat 64 i).toNat <
        (p.stackBase os.profile).toNat + stackWritable os.profile := write.2
    rw [g.baseNat] at lt
    change stackWritable os.profile ≤ p.sp.toNat at lo
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat] at lt
    omega

theorem restored {r : Cpu} (e : Loaded load a) (c : Control a m s)
    (memory : r.mem = s.mem) (live : r.ms = s.ms)
    (pc : r.rip = (buffers a).ret) (status : r.regs.rax = StreamNew.status a.input.layout (original a))
    (stack : r.regs.rsp = (buffers a).sp + 8)
    (env : Quic.HeapFree.X86_64.ambient r = Quic.HeapFree.X86_64.ambient s)
    (regs : ∀ j, Quic.HeapFree.X86_64.preserved j → r.regs.get j = a.initial.regs.get j) :
    Done a m r := by
  have f : Framed a r := by unfold Framed; rw [memory]; exact c.frame
  have lr : r.rip = continuation a.caller := by rw [pc,e.caller]; exact e.returning
  exact ⟨f,by rw [memory]; exact c.view,pc,status,lr,stack,live.trans c.live,regs,
    env.trans c.ambient⟩

end Quic.StreamNew.X86_64
