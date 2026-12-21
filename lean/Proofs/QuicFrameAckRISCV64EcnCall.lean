import Proofs.QuicFrameAckRISCV64EcnPrep
import Proofs.QuicFrameAckEcnInput
import Proofs.QuicFrameAckRISCV64DecoderFrame
import Proofs.QuicFrameAckRISCV64Launch

noncomputable section
namespace Quic.FrameAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView)
open Quic.Baseline (Region Equal)
open Quic.HeapFree.Registered (inside)
open Quic.Put24.Contract (Load)
open Quic.FrameAck.Registered
open Quic.StreamFree.Registered (wordAt submem subvalid)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.TPRead.Registered (readsImage)
open Quic.Lookup (atByte)

set_option maxRecDepth 30000
set_option maxHeartbeats 18000000


open Quic.Slot.Registered (Obs)

variable {l : Load .linuxRV} {a : Invocation}

def ecnCallLog (a : Invocation) (i : Nat) (wire : Wire) (rest : Children RAMMachine) :
    List (Observation (decoderChildren a rest).Log) :=
  (ecnPrepLog a.b).map Observation.step ++
    [.step (callEvent a.b .ecn),.nested .triple (.inl (decoderTrace a .ecn i wire))]

theorem ecnCall (e : Loaded l a) (d : DecoderLease a)
    {x : Packet} {u0 : RAMMachine} {i prior index : Nat} {wire : Wire} {ys : Slots}
    (act0 : Active l a x.q u0 408)
    (bank0 : Working .linuxRV a.b (bytes a a.initial) (bytes a u0) (loopSlots a 0 prior index) ys)
    (cursor : HasWord u0 18 (a.b.packet + BitVec.ofNat 64 i))
    (stop : HasWord u0 19 (packetEnd a.b))
    (count0 : HasWord u0 24 (BitVec.ofNat 64 index))
    (le : i ≤ a.b.stop) (input : bytesAt a.b (bytes a a.initial) i = wire) (rest : Children RAMMachine) :
    ∃ t, Route engine .linuxRV a.b (decoderChildren a rest) (ecnCallLog a i wire rest) u0 t ∧
      Active l a x.q t 430 ∧
      Working .linuxRV a.b (bytes a a.initial) (bytes a t) (loopSlots a 0 prior index) ys ∧
      TripleSite.ecn.Decoded .linuxRV a.b i wire (bytes a t) (t.regs.get? .x10) ∧
      (decoderTrace a .ecn i wire).length ≤ 320 ∧
      HasWord t 24 (BitVec.ofNat 64 index) := by
  have g := e.geometry
  obtain ⟨v,prep,act,bank,pkt,bounds,output,count⟩ :=
    ecnPrep e (i := i) (prior := prior) (index := index) act0 bank0 cursor stop count0
  let s := callStep l.actualEntry 426 (a.b.child .triple) v
  have aligned : (a.b.child .triple).toNat%4 = 0 := by
    rw [← TripleSite.ecn.entry e.located]
    let k := a.calls (Call.ecn.index .linuxRV)
    change k.actualEntry.toNat%4 = 0
    have fixed : k.slide = 0 := k.elfFixed (.inr (.inr rfl))
    have linked : k.linkedEntry = V3.Linked.entry .linuxRV := (e.link (Call.ecn.index .linuxRV)).1
    rw [k.entryIdentity,fixed,linked]
    decide
  obtain ⟨callPath,start⟩ := launch .ecn e act bank aligned
  change Launched a (bytes a a.initial)
    ((120,BitVec.ofNat 64 a.b.stop)::(112,BitVec.ofNat 64 i)::loopSlots a 0 prior index) ys .ecn s at start
  have firstWord : wordAt (bytes a s) (cell .linuxRV a.b 112) = BitVec.ofNat 64 i :=
    start.bank.bank.value 112 _ (by simp)
  have lastWord : wordAt (bytes a s) (cell .linuxRV a.b 112+8) = BitVec.ofNat 64 a.b.stop := by
    rw [cell,BitVec.add_assoc]
    exact start.bank.bank.value 120 _ (by simp)
  have ready : DecoderReady a s .ecn i := by
    refine ⟨start.frame,le,firstWord,lastWord,start.pc,start.sp,
      pkt.callKeep (by decide),bounds.callKeep (by decide),output.callKeep (by decide),start.link⟩

  obtain ⟨t,run,abi,fr,present,decoded,limit⟩ := runDecoder e d ready input rest
  obtain ⟨frame,diff⟩ := decoderFrame (t := t) e d ready abi present fr
  have trim := start.bank.restrict (zs := loopSlots a 0 prior index)
    (fun _ hv => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hv))
  have working := trim.stackChange (u := bytes a t) g (d := 128) (n := 32)
    (by decide) (by decide)
    (by exact diff)
    (by intro j hj;simp [loopSlots,held,saved] at hj;omega)
  obtain ⟨pc,_,keep⟩ := abi
  have next : t.regs.get? .PC = some (address l.actualEntry 430) := by
    rw [← e.located.entry];exact pc
  have preserve {n : Nat} {w : Address} (val : HasWord v n w)
      (notLink : xreg n ≠ .x1) (stay : ¬ V3.RVBody.scratch (xreg n)) :
      HasWord t n w := by
    have old : HasWord s n w := val.callKeep notLink
    unfold HasWord at *
    split <;> rename_i test
    · simpa only [if_pos test] using old
    · rw [keep _ stay]
      simpa only [if_neg test] using old
  have now : Active l a x.q t 430 :=
    ⟨⟨next,frame⟩,
      preserve act.sp (by decide) (by simp [V3.RVBody.scratch,xreg]),
      preserve act.arena (by decide) (by simp [V3.RVBody.scratch,xreg]),
      preserve act.work (by decide) (by simp [V3.RVBody.scratch,xreg]),
      preserve act.space (by decide) (by simp [V3.RVBody.scratch,xreg]),
      preserve act.connection (by decide) (by simp [V3.RVBody.scratch,xreg]),
      preserve act.ranges (by decide) (by simp [V3.RVBody.scratch,xreg])⟩
  exact ⟨t,(Route.block prep (ecnPrepScope e)).append
    ((Route.block callPath (callScope e .ecn)).append run),now,working,decoded,limit,
    preserve count (by decide) (by simp [V3.RVBody.scratch,xreg])⟩

end Quic.FrameAck.RISCV64
