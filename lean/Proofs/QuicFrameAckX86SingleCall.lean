import Proofs.QuicFrameAckSingleOutcome
import Proofs.QuicFrameAckX86WriteReply
import Proofs.QuicFrameAckX86SingleGrant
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

open Quic.TPRead (Stores window)
open Quic.TPRead.Registered (count_eq readsImage)

open Quic.TPRead (scratch_width)
open Quic.TPRead.Registered (decodedStatus decodedMemory decoderStatus decoderMemory)

theorem singleCall (e : Loaded l a) (z : SingleGrant a) (rest : Children Cpu)
    {q : Input} {xs ys : Slots}
    (act : Active a q s 295)
    (bank : Working os.profile a.b m (bytes s.mem) ((40,count wire)::xs) ys)
    (away : ∀ j ∈ xs.map Prod.fst, sharedOffset os.profile+32 ≤ j ∨ j+8 ≤ sharedOffset os.profile+16)
    (data : Stores (byte (bytes s.mem)) (a.b.slot os.profile) (window wire))
    (inp : s.regs.rdi = (a.b.slot os.profile))
    (cap : s.regs.rsi = (arg os.profile a.b 8))
    (dst : s.regs.rdx = (arg os.profile a.b 16)) :
    ∃ t, Route engine os.profile a.b (decoderChildren a (spaceChildren a (singleChildren a rest)))
      [.step (callEvent os.profile a.b .first),
       .nested .single (.inr (.inr (.inl (varintLog os.profile a.b wire))))] s t ∧
      Active a q t 300 ∧
      SingleResult os.profile a.b m (bytes t.mem) xs ys wire (some t.regs.rax) ∧
      t.regs.rbp = s.regs.rbp ∧ t.regs.r12 = s.regs.r12 ∧
      (varintLog os.profile a.b wire).length ≤ 67 := by
  let u := invoke a.b .first s
  have g := e.geometry
  have canon : canonical (a.b.child .single) = true := by
    simpa [relativeAddress] using z.canonicalCode 0 (by decide)
  obtain ⟨callPath,start⟩ := launch .first e act bank canon
  change Launched a m ((40,count wire)::xs) ys .first u at start
  have word : wordAt (bytes u.mem) (arg os.profile a.b 8) = count wire := by
    rw [arg_eq]
    have addr : scratchAt os.profile a.b 8 = cell os.profile a.b 40 := by cases os <;> rfl
    rw [addr]
    exact start.bank.bank.value _ _ List.mem_cons_self
  have wr : writes os.profile a.b (childSP os.profile a.b) 8 := by
    have slot := g.linkSlot
    rw [show os.profile.stack = 8 by cases os <;> rfl] at slot
    exact .inr (.inr (.inr slot))
  have link := (store_at (s := s) e act.frame (t := u) (w := resume a.b .first) wr
    (by rw [← start.sp];rfl)).2
  have staged := linkPreservesSlot g (by cases os <;> rfl) link
    (by rw [copy_size];omega) data
  have ready : SingleReady a u wire := by
    refine ⟨start.frame,start.direction,start.live,start.pc,start.link,start.sp,inp,cap,dst,?_,?_⟩
    · change u.mem.readSize .q s.regs.rsi = _
      rw [cap,read_word _ _ (g.argFit (by decide))]
      exact word
    · intro i hi
      have v := staged i hi
      unfold byte at v
      exact (congrArg UInt8.toBitVec (Quic.StreamAdvance.X86_64.bytes_address u.mem
        (Quic.Equal.address (a.b.slot os.profile) i))).symm.trans v
  obtain ⟨t,run,limit,pc,ret,memory⟩ := ready.execute e z rest
  obtain ⟨status,mem⟩ := ready.result ret memory
  obtain ⟨f,reply⟩ := writeReply (wire := wire) e start.frame mem
  have base := start.bank.restrict (zs := xs) (fun _ h => List.mem_cons_of_mem _ h)
  have result := singleOutcome g base away (congrArg some status) reply
  refine ⟨t,(Route.block callPath (callScope e .first)).append run,?_,result,?_,?_,limit⟩
  · have ambient : Quic.HeapFree.X86_64.ambient t = Quic.HeapFree.X86_64.ambient u := by
      have eq := ret.2.2.1
      simp only [Quic.Vget.X86_64.ambient,Prod.mk.injEq] at eq
      simp only [Quic.HeapFree.X86_64.ambient,Prod.mk.injEq]
      exact ⟨eq.2.2.2.2.2,eq.1,eq.2.1,eq.2.2.1,eq.2.2.2.1,eq.2.2.2.2.1⟩
    refine ⟨f,pc,?_,?_,?_,?_,?_,ret.2.1,(congrArg Prod.fst ambient).trans act.direction,
      ambient.trans act.ambient⟩
    all_goals rw [ret.2.2.2]
    · change s.regs.rsp-8+8 = _
      rw [BitVec.sub_add_cancel,act.sp]
    · exact act.arena
    · exact act.work
    · exact act.space
    · exact act.connection
  all_goals rw [ret.2.2.2];rfl

end Quic.FrameAck.X86_64
