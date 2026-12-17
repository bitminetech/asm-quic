import Proofs.QuicConnFreeX86Successor
import Proofs.QuicConnFreeX86Fetch
import Proofs.QuicConnFreeX86Bound
import Proofs.QuicStreamAdvanceX86Memory
import Proofs.QuicConnFreeFence

namespace Quic.ConnFree.X86_64

open X86
open Quic.Baseline Quic.ConnFree.Registered
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

variable {m : Bytes} {off i : Nat}
open Quic.StreamFree (shape)
open Quic.HeapAlloc (Heap)

variable {j : Nat}

theorem Held.push_output (e : Loaded load a) (h : Held a m s) (stack : s.regs.rsp = frameBase (buffers a))
    (dest : Address) :
    let t := {s with regs := {s.regs with rsp := s.regs.rsp - 8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := dest}
    Held a m t ∧ t.regs.rsp = (buffers a).sp - 128 ∧
    t.mem.readSize .q t.regs.rsp = s.rip + 5 ∧
    wordAt (bytes t.mem) (outputCell (buffers a)) = wordAt (bytes s.mem) (outputCell (buffers a)) := by
  let t := {s with regs := {s.regs with rsp := s.regs.rsp - 8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := dest}
  have addr : s.regs.rsp-8 = (buffers a).sp-128 := by rw [stack]; unfold frameBase; bv_omega
  have cell := nested_slot e
  obtain ⟨f,mem⟩ := store_at e h.frame (t := t) (w := s.rip+5) (.inr cell.write) (by rw [← addr])
  refine ⟨⟨f,?_,?_,h.live,h.ambient,h.state,h.conn⟩,addr,?_,?_⟩
  · change View _ (bytes t.mem) m
    rw [mem]
    exact h.view.stack e.geometry cell.read _
  · change Spill _ _ (bytes t.mem)
    rw [mem]
    have eq : (buffers a).sp-128 = (buffers a).stackBase os.profile + BitVec.ofNat 64 128 := by
      unfold Buffers.stackBase
      rw [(sizes os (buffers a)).stack]
      bv_omega
    rw [eq]
    exact free_cell e (by decide) (by decide) h.spill _
  · change t.mem.readSize .q (s.regs.rsp-8) = _
    rw [addr,read_word _ _ cell.fit,mem,wordWritten]
  · change wordAt (bytes t.mem) _ = _
    rw [mem]
    apply wordPreserved
    left
    have lo := e.geometry.stackNonWrapping
    rw [(sizes os (buffers a)).stack] at lo
    unfold outputCell frameBase
    bv_omega

theorem dispatch (e : Loaded load a) (h : ReadNext a m s i j)
    (valid : i < a.input.layout.streams) :
    ∃ t, Runs a ((streamCall (buffers a) a.input.layout i).drop 3) s t ∧
      ChildStart a m t ∧ t.regs.r12 = BitVec.ofNat 64 j ∧
      readLE (bytes t.mem) (outputCell (buffers a)).toNat 8 = a.input.layout.base.slot i := by
  have c := h.control
  have decode {b : Bytes} (word : wordAt b (outputCell (buffers a)) =
      BitVec.ofNat 64 (a.input.layout.base.slot i)) :
      readLE b (outputCell (buffers a)).toNat 8 = a.input.layout.base.slot i := by
    have small : readLE b (outputCell (buffers a)).toNat 8 < 2^64 :=
      Quic.StreamDropRx.readLE_bound _ _ _
    have seen := congrArg BitVec.toNat word
    unfold wordAt at seen
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt small] at seen
    exact seen.trans ((a.input.arena e.geometry).slot_word valid)
  have p0 : At a s 297 := c.atPC h.pc
  let u1 : Cpu := {s with regs := {s.regs with rsi := s.regs.rsp + 40}, rip := s.rip+5}
  have r0 := site66 e p0
  have p1 : At a u1 302 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.rip + 5 = _
    rw [p0.pc,BitVec.add_assoc]
    rfl
  let u2 : Cpu := {u1 with regs := {u1.regs with rdi := u1.regs.r15}, rip := u1.rip+3}
  have r1 := site67 e p1
  have p2 : At a u2 305 := by
    refine ⟨?_,c.live,c.frame⟩
    change u1.rip + 3 = _
    rw [p1.pc,BitVec.add_assoc]
    rfl
  let u3 : Cpu := {u2 with regs := {u2.regs with rsp := u2.regs.rsp-8}, mem := u2.mem.writeSize .q (u2.regs.rsp-8) (u2.rip+5), rip := u2.rip+5+(7162)}
  have target : u2.rip+5+7162 = (buffers a).streamEntry := by
    rw [p2.pc]; exact stream_target e
  have ret : u2.rip + 5 = (streamArgs (buffers a)).ret := by
    rw [p2.pc,BitVec.add_assoc]; rfl
  have r2 := site68 e p2 (by
    rw [target]
    have h := (e.codeExecutable _ (Part.member .stream _ _) _
      (e.geometry.site .stream (d := 0) (by rw [(sizes os (buffers a)).stream]; decide))).2
    simpa [Part.region,Buffers.stream] using h)
  have held : Held a m u2 := c.held.move rfl rfl rfl rfl rfl
  obtain ⟨post,sp,link,arg⟩ := held.push_output e c.sp (u2.rip+5+7162)
  have offset : wordAt (bytes u3.mem) (outputCell (buffers a)) =
      BitVec.ofNat 64 (a.input.layout.base.slot i) := arg.trans h.offset
  refine ⟨u3,?_,⟨post,target,c.state,congrArg (·+40) c.sp,sp,link.trans ret⟩,
    h.link,decode offset⟩
  have run := (r0.append r1).append r2
  have callsp : u2.regs.rsp-8#64 = (buffers a).sp - 128 := sp
  simp [observe] at run
  simp only [p0.pc,p1.pc,p2.pc,callsp] at run
  exact run

end Quic.ConnFree.X86_64
