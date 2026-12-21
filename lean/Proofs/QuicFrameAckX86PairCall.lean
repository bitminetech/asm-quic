import Proofs.QuicFrameAckX86PairRun
namespace Quic.FrameAck.X86_64
open X86
open Quic.Baseline Quic.FrameAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.X86_64 (read_word)
variable {s : Cpu}

open Quic.Vget (relativeAddress)
open Quic.TPRead (copy_size)
open Quic.TPRead.Registered (Before before_append before_cons before_nil before_flatMap before_site count)
variable {t : Cpu}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}

open Quic.Vget (TraceEvent)

open Quic.TPRead (Stores)
open Quic.TPRead.Registered (count_eq readsImage)

open Quic.TPRead (scratch_width)
open Quic.TPRead.Registered (decodedStatus decodedMemory decoderStatus decoderMemory)

theorem pairCall (e : Loaded l a) (d : PairGrant l a) (z : SingleGrant a) (rest : Children Cpu)
    {q : Input} {xs ys : Slots}
    (act : Active a q s 476)
    (bank : Working os.profile a.b m (bytes s.mem) ((48,clipped .extra wire)::xs) ys)
    (away : PairAway os.profile xs)
    (data : Stores (byte (bytes s.mem)) (a.b.slot os.profile) (window .extra wire))
    (inp : s.regs.rdi = (a.b.slot os.profile))
    (cap : s.regs.rsi = (arg os.profile a.b 16))
    (dst : s.regs.rdx = (arg os.profile a.b 24)) :
    ∃ t, Route engine os.profile a.b (decoderChildren a (spaceChildren a (singleChildren a (pairChildren a rest))))
      [.step (callEvent os.profile a.b .extra),
       .nested .pair (.inr (.inr (.inr (.inl (pairLog os.profile a.b wire)))))] s t ∧
      Active a q t 481 ∧
      PairResult os.profile a.b m (bytes t.mem) xs ys wire (some t.regs.rax) ∧
      t.regs.rbp = s.regs.rbp ∧ t.regs.r12 = s.regs.r12 ∧
      (pairLog os.profile a.b wire).length ≤ 272 := by
  let u := invoke a.b .extra s
  have g := e.geometry
  have canon : canonical (a.b.child .pair) = true := by
    simpa [relativeAddress] using d.canon 0 (by decide)
  obtain ⟨callPath,start⟩ := launch .extra e act bank canon
  change Launched a m ((48,clipped .extra wire)::xs) ys .extra u at start
  have word : wordAt (bytes u.mem) (arg os.profile a.b 16) = clipped .extra wire := by
    rw [arg_eq]
    have addr : scratchAt os.profile a.b 16 = cell os.profile a.b 48 := by cases os <;> rfl
    rw [addr]
    exact start.bank.bank.value _ _ List.mem_cons_self
  have wr : writes os.profile a.b (childSP os.profile a.b) 8 := by
    have slot := g.linkSlot
    rw [show os.profile.stack = 8 by cases os <;> rfl] at slot
    exact .inr (.inr (.inr slot))
  have link := (store_at (s := s) e act.frame (t := u) (w := resume a.b .extra) wr
    (by rw [← start.sp];rfl)).2
  have staged := linkPreservesSlot g (by cases os <;> rfl) link
    (window_le .extra wire) data
  have ready : PairReady a u wire := by
    refine ⟨start.frame,start.direction,start.live,start.pc,start.link,start.sp,inp,cap,dst,?_,?_⟩
    · change u.mem.readSize .q s.regs.rsi = _
      rw [cap,read_word _ _ (g.argFit (by decide))]
      exact word
    · intro i hi
      have v := staged i hi
      unfold byte at v
      exact (congrArg UInt8.toBitVec (Quic.StreamAdvance.X86_64.bytes_address u.mem
        (Quic.Equal.address (a.b.slot os.profile) i))).symm.trans v
  have base := start.bank.restrict (zs := xs) (fun _ h => List.mem_cons_of_mem _ h)
  obtain ⟨t,run,f,pc,ret,result,limit⟩ := ready.execute e d z rest base away
  obtain ⟨ambient,live,sp,rbx,bp,r12,r13,r14,r15⟩ := ret
  refine ⟨t,(Route.block callPath (callScope e .extra)).append run,?_,result,?_,?_,limit⟩
  · have ambient : Quic.HeapFree.X86_64.ambient t = Quic.HeapFree.X86_64.ambient u := by
      have eq := ambient
      simp only [Quic.Vget.X86_64.ambient,Prod.mk.injEq] at eq
      simp only [Quic.HeapFree.X86_64.ambient,Prod.mk.injEq]
      exact ⟨eq.2.2.2.2.2,eq.1,eq.2.1,eq.2.2.1,eq.2.2.2.1,eq.2.2.2.2.1⟩
    refine ⟨f,pc,?_,?_,?_,?_,?_,live,(congrArg Prod.fst ambient).trans act.direction,
      ambient.trans act.ambient⟩
    · rw [sp]
      change s.regs.rsp-8+8 = _
      rw [BitVec.sub_add_cancel,act.sp]
    · exact r15.trans act.arena
    · exact r14.trans act.work
    · exact r13.trans act.space
    · exact rbx.trans act.connection
  · exact bp
  · exact r12

end Quic.FrameAck.X86_64
