import Proofs.QuicFrameAckSingleOutcome
import Proofs.QuicFrameAckARM64WriteReply
import Proofs.QuicFrameAckARM64SingleGrant
namespace Quic.FrameAck.ARM64
open Quic.Baseline Quic.FrameAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.ARM64 (read_word)
variable {s : Arm64.State}

open Quic.Vget (relativeAddress)
open Quic.TPRead (copy_size)
open Quic.TPRead.Registered (Before before_append before_cons before_nil before_flatMap before_site count)
open Arm64
variable {t : Arm64.State}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}

open Quic.TPRead (Stores window)
open Quic.TPRead.Registered (count_eq readsImage)

open Quic.TPRead (scratch_width)
open Quic.TPRead.Registered (decodedStatus decodedMemory decoderStatus decoderMemory)

theorem singleCall (e : Loaded l a) (z : SingleGrant a) (rest : Children Arm64.State)
    {q : Input} {xs ys : Slots}
    (act : Active a q s 256)
    (bank : Working os.profile a.b m (bytes s.mem) ((104,count wire)::xs) ys)
    (away : ∀ j ∈ xs.map Prod.fst, sharedOffset os.profile+32 ≤ j ∨ j+8 ≤ sharedOffset os.profile+16)
    (data : Stores (byte (bytes s.mem)) (a.b.slot os.profile) (window wire))
    (inp : reg s 0 = (a.b.slot os.profile))
    (cap : reg s 1 = (arg os.profile a.b 8))
    (dst : reg s 2 = (arg os.profile a.b 16)) :
    ∃ t, Route engine os.profile a.b (decoderChildren a (spaceChildren a (singleChildren a rest)))
      [.step (callEvent a.b .first),
       .nested .single (.inr (.inr (.inl (varintLog os.profile a.b wire))))] s t ∧
      Active a q t 260 ∧
      SingleResult os.profile a.b m (bytes t.mem) xs ys wire (some (reg t 0)) ∧
      reg t 20 = reg s 20 ∧ reg t 21 = reg s 21 ∧ reg t 24 = reg s 24 ∧
      (varintLog os.profile a.b wire).length ≤ 67 := by
  let u := invoke a.b .first s
  have g := e.geometry
  obtain ⟨callPath,start⟩ := launch .first e act bank
  change Launched a m ((104,count wire)::xs) ys .first u at start
  have word : wordAt (bytes u.mem) (arg os.profile a.b 8) = count wire := by
    rw [arg_eq]
    have addr : scratchAt os.profile a.b 8 = cell os.profile a.b 104 := by cases os <;> rfl
    rw [addr]
    exact start.bank.bank.value _ _ List.mem_cons_self
  have ready : SingleReady a u wire := by
    refine ⟨start.frame,start.live,start.pc,start.link,act.sp,inp,cap,dst,?_,?_⟩
    · change u.mem.read64 (reg s 1) = _
      rw [cap,read_word _ _ (g.argFit (by decide))]
      exact word
    · intro i hi
      have v := data i hi
      unfold byte at v
      exact (congrArg UInt8.toBitVec (Quic.StreamAdvance.ARM64.bytes_address s.mem
        (Quic.Equal.address (a.b.slot os.profile) i))).symm.trans v
  obtain ⟨t,run,limit,pc,ret,memory⟩ := ready.execute e z rest
  obtain ⟨status,mem⟩ := ready.result ret memory
  obtain ⟨f,reply⟩ := writeReply (wire := wire) e start.frame mem
  have base := start.bank.restrict (zs := xs) (fun _ h => List.mem_cons_of_mem _ h)
  have result := singleOutcome g base away (congrArg some status) reply
  refine ⟨t,(Route.block callPath (callScope e .first)).append run,?_,result,?_,?_,?_,limit⟩
  · have sp : t.sp = u.sp := by
      have eq := congrArg Arm64.State.sp ret.2.2.1
      exact eq
    have vec : t.vregs = u.vregs := by
      have eq := congrArg Arm64.State.vregs ret.2.2.1
      exact eq
    exact ⟨f,pc,sp.trans act.sp,
      (ret.2.2.2.2 27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans act.arena,
      (ret.2.2.2.2 28 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans act.work,
      (ret.2.2.2.2 22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans act.space,
      (ret.2.2.2.2 19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans act.connection,
      (ret.2.2.2.2 23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans act.ranges,
      ret.2.1,vec.trans act.vectors,(ret.2.2.2.2 18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans act.platform⟩
  · exact (ret.2.2.2.2 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact (ret.2.2.2.2 21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact (ret.2.2.2.2 24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))

end Quic.FrameAck.ARM64
