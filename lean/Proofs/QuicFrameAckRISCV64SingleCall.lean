import Proofs.QuicFrameAckSingleOutcome
import Proofs.QuicFrameAckRISCV64WriteReply
import Proofs.QuicFrameAckRISCV64SingleGrant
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

open Quic.TPRead (Stores window)
open Quic.TPRead.Registered (count_eq readsImage)

open Quic.TPRead (scratch_width)
open Quic.TPRead.Registered (decodedStatus decodedMemory decoderStatus decoderMemory)
open Quic.RISCV64.WordRAM

theorem singleCall (e : Loaded l a) (z : SingleGrant a) (rest : Children RAMMachine)
    {q : Input} {xs ys : Slots}
    (act : Active l a q s 214)
    (bank : Working .linuxRV a.b m (bytes a s) ((120,count wire)::xs) ys)
    (away : ∀ j ∈ xs.map Prod.fst, sharedOffset .linuxRV+32 ≤ j ∨ j+8 ≤ sharedOffset .linuxRV+16)
    (data : Stores (byte (bytes a s)) (a.b.slot .linuxRV) (window wire))
    (inp : HasWord s 10 (a.b.slot .linuxRV))
    (cap : HasWord s 11 (arg .linuxRV a.b 8))
    (dst : HasWord s 12 (arg .linuxRV a.b 16)) :
    ∃ t, Route engine .linuxRV a.b (decoderChildren a (spaceChildren a (singleChildren a rest)))
      [.step (callEvent a.b .first),
       .nested .single (.inr (.inr (.inl (varintLog a.b wire))))] s t ∧
      Active l a q t 218 ∧
      SingleResult .linuxRV a.b m (bytes a t) xs ys wire (t.regs.get? .x10) ∧
      (∀ v, HasWord s 18 v → HasWord t 18 v) ∧ (∀ v, HasWord s 19 v → HasWord t 19 v) ∧
      (∀ v, HasWord s 22 v → HasWord t 22 v) ∧
      (varintLog a.b wire).length ≤ 67 := by
  let u := callStep l.actualEntry 214 (a.b.child .single) s
  have g := e.geometry
  have aligned : (a.b.child .single).toNat % 4 = 0 := by
    rw [singleBase e,(a.calls _).entryIdentity,(e.link _).1,(e.link _).2.2,l.elfFixed (by simp)]
    decide +kernel
  obtain ⟨callPath,start⟩ := launch .first e act bank aligned
  change Launched a m ((120,count wire)::xs) ys .first u at start
  have word : wordAt (bytes a u) (arg .linuxRV a.b 8) = count wire := by
    rw [arg_eq]
    have addr : scratchAt .linuxRV a.b 8 = cell .linuxRV a.b 120 := by rfl
    rw [addr]
    exact start.bank.bank.value _ _ List.mem_cons_self
  have ready : SingleReady a u wire := by
    have top : HasWord u 2 (a.b.fp .linuxRV) := act.sp.callKeep (by decide)
    refine ⟨start.pc,start.frame,start.link,top,inp.callKeep (by decide),cap.callKeep (by decide),
      dst.callKeep (by decide),(mappedWord (g.argFit (by decide)) rfl).trans word,?_⟩
    intro i hi
    have eq (v : Address) : mappedBytes (mapping a u) v 1 = byte (bytes a s) v := by
      simp only [byte,bytes,mappedBytesView,if_pos v.isLt,BitVec.ofNat_toNat]
      rfl
    exact (eq _).trans (data i hi)
  obtain ⟨t,run,limit,pc,cfg,ret,memory,present⟩ := ready.execute e z rest
  obtain ⟨status,mem⟩ := ready.result ret memory
  obtain ⟨f,reply⟩ := writeReply (wire := wire) e z (controlBack ret) mem
  have base := start.bank.restrict (zs := xs) (fun _ h => List.mem_cons_of_mem _ h)
  have result := singleOutcome g base away status reply
  have keep (i : Nat) (v : Address) (src : HasWord u i v)
      (ok : xreg i ≠ .PC ∧ xreg i ≠ .nextPC ∧ xreg i ≠ .x10 ∧ xreg i ≠ .x13 ∧ xreg i ≠ .x14 ∧
        xreg i ≠ .x15 ∧ xreg i ≠ .x16 ∧ xreg i ≠ .x17) : HasWord t i v := by
    obtain ⟨a0,a1,a2,a3,a4,a5,a6,a7⟩ := ok
    unfold HasWord at *
    rw [ret.2.2 _ a0 a1 a2 a3 a4 a5 a6 a7]
    exact src
  refine ⟨t,(Route.block callPath (callScope e .first)).append run,?_,result,?_,?_,?_,limit⟩
  · have target : t.regs.get? .PC = some (address l.actualEntry 218) := by
      rw [← e.located.entry];exact pc
    exact ⟨⟨target,start.frame.trans f present⟩,
      keep _ _ (act.sp.callKeep (by decide)) (by decide),
      keep _ _ (act.arena.callKeep (by decide)) (by decide),
      keep _ _ (act.work.callKeep (by decide)) (by decide),
      keep _ _ (act.space.callKeep (by decide)) (by decide),
      keep _ _ (act.connection.callKeep (by decide)) (by decide),
      keep _ _ (act.ranges.callKeep (by decide)) (by decide)⟩
  all_goals exact fun _ h => keep _ _ (h.callKeep (by decide)) (by decide)

end Quic.FrameAck.RISCV64
