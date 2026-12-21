import Proofs.QuicFrameAckRISCV64PairRun
noncomputable section
namespace Quic.FrameAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.FrameAck.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.Vget (relativeAddress)
open Quic.TPRead (copy_size)
open Quic.TPRead.Registered (Before before_append before_cons before_nil before_flatMap before_site count)
open Quic.Put24.Contract (Profile)
variable {t : RAMMachine}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}

open Quic.Vget (TraceEvent)

open Quic.TPRead (Stores)
open Quic.TPRead.Registered (count_eq readsImage)

open Quic.TPRead (scratch_width)
open Quic.TPRead.Registered (decodedStatus decodedMemory decoderStatus decoderMemory)
open Quic.RISCV64.WordRAM

theorem pairCall (e : Loaded l a) (d : PairGrant l a) (rest : Children RAMMachine)
    {q : Input} {xs ys : Slots}
    (act : Active l a q s 326)
    (bank : Working .linuxRV a.b m (bytes a s) ((128,clipped .extra wire)::xs) ys)
    (away : PairAway .linuxRV xs)
    (data : Stores (byte (bytes a s)) (a.b.slot .linuxRV) (window .extra wire))
    (inp : HasWord s 10 (a.b.slot .linuxRV))
    (cap : HasWord s 11 (arg .linuxRV a.b 16))
    (dst : HasWord s 12 (arg .linuxRV a.b 24)) :
    ∃ t, Route engine .linuxRV a.b (decoderChildren a (spaceChildren a (singleChildren a (pairChildren a rest))))
      [.step (callEvent a.b .extra),
       .nested .pair (.inr (.inr (.inr (.inl (pairLog a.b wire)))))] s t ∧
      Active l a q t 330 ∧
      PairResult .linuxRV a.b m (bytes a t) xs ys wire (t.regs.get? .x10) ∧
      (∀ v, HasWord s 18 v → HasWord t 18 v) ∧ (∀ v, HasWord s 19 v → HasWord t 19 v) ∧
      (∀ v, HasWord s 22 v → HasWord t 22 v) ∧
      (∀ v, HasWord s 23 v → HasWord t 23 v) ∧ (∀ v, HasWord s 24 v → HasWord t 24 v) ∧
      (pairLog a.b wire).length ≤ 288 := by
  let u := callStep l.actualEntry 326 (a.b.child .pair) s
  have g := e.geometry
  have aligned : (a.b.child .pair).toNat % 4 = 0 := by
    rw [← pairBase e s,(pairPosition e s).1]
    decide +kernel
  obtain ⟨callPath,start⟩ := launch .extra e act bank aligned
  change Launched a m ((128,clipped .extra wire)::xs) ys .extra u at start
  have word : wordAt (bytes a u) (arg .linuxRV a.b 16) = clipped .extra wire := by
    rw [arg_eq]
    have addr : scratchAt .linuxRV a.b 16 = cell .linuxRV a.b 128 := by rfl
    rw [addr]
    exact start.bank.bank.value _ _ List.mem_cons_self
  have ready : PairReady a u wire := by
    have top : HasWord u 2 (a.b.fp .linuxRV) := act.sp.callKeep (by decide)
    refine ⟨start.pc,start.frame,start.link,by simpa [childSP,Profile.stack] using top,inp.callKeep (by decide),cap.callKeep (by decide),
      dst.callKeep (by decide),(mappedWord (g.argFit (by decide)) rfl).trans word,?_⟩
    intro i hi
    have eq (v : Address) : mappedBytes (mapping a u) v 1 = byte (bytes a s) v := by
      simp only [byte,bytes,mappedBytesView,if_pos v.isLt,BitVec.ofNat_toNat]
      rfl
    exact (eq _).trans (data i hi)
  have base := start.bank.restrict (zs := xs) (fun _ h => List.mem_cons_of_mem _ h)
  obtain ⟨t,run,f,pc,ret,result,limit⟩ := pairExecute ready e d rest base away
  have keep (i : Nat) (v : Address) (src : HasWord u i v)
      (ok : ¬ ScratchRegister (xreg i)) : HasWord t i v := by
    unfold HasWord at *
    rw [ret.2.2 _ ok]
    exact src
  refine ⟨t,(Route.block callPath (callScope e .extra)).append run,?_,result,?_,?_,?_,?_,?_,limit⟩
  · have target : t.regs.get? .PC = some (address l.actualEntry 330) := by
      rw [← e.located.entry];exact pc
    exact ⟨⟨target,f⟩,
      keep _ _ (act.sp.callKeep (by decide)) (by unfold ScratchRegister;decide),
      keep _ _ (act.arena.callKeep (by decide)) (by unfold ScratchRegister;decide),
      keep _ _ (act.work.callKeep (by decide)) (by unfold ScratchRegister;decide),
      keep _ _ (act.space.callKeep (by decide)) (by unfold ScratchRegister;decide),
      keep _ _ (act.connection.callKeep (by decide)) (by unfold ScratchRegister;decide),
      keep _ _ (act.ranges.callKeep (by decide)) (by unfold ScratchRegister;decide)⟩
  all_goals exact fun _ h => keep _ _ (h.callKeep (by decide)) (by unfold ScratchRegister;decide)

end Quic.FrameAck.RISCV64
