import Proofs.QuicFrameAckSingleReply
import Proofs.QuicFrameAckRISCV64SingleRun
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

theorem controlBack {d : SingleConfig}
    (ret : Quic.Vget.RISCV64.NormalReturn (singleContext a s d) t) :
    ControlsAgree s t := by
  intro j hj
  simp only [ScratchRegister,not_or] at hj
  obtain ⟨pc,nx,_,_,_,r10,_,_,r13,r14,r15,r16,r17⟩ := hj
  exact (ret.2.2 j pc nx r10 r13 r14 r15 r16 r17).symm

theorem writeReply (e : Loaded l a) (z : SingleGrant a) (ctrl : ControlsAgree s t)
    (mem : t.mem = decodedMemory wire s.mem (fun w v =>
      let ptr := a.physical (arg .linuxRV a.b 16)
      (patchWord (patchWord s ptr w) (relativeAddress ptr 8) v).mem)) :
    ResidentFrame a.footprint s t ∧ bytes a t = replyBytes .linuxRV a.b (bytes a s) wire := by
  unfold replyBytes decodedMemory at *
  cases eq : (EthLib.Networking.Quic.Varint.decodeList wire).toOption <;> rw [eq] at mem
  · change t.mem = s.mem at mem
    exact ⟨⟨ctrl,fun i _ => by rw [mem],fun i hi => by rw [mem];exact hi⟩,bytes_mem_congr mem⟩
  · rename_i pair
    obtain ⟨n,ys⟩ := pair
    let w := BitVec.ofNat 64 (Quic.TPRead.width wire)
    let v := BitVec.ofNat 64 n.val
    let ptr := arg .linuxRV a.b 16
    let out := arg .linuxRV a.b 24
    have dest : relativeAddress (a.physical ptr) 8 = a.physical out := by
      have eq : relativeAddress ptr 8 = out := by
        unfold ptr out arg relativeAddress
        rw [BitVec.add_assoc];rfl
      rw [← eq]
      exact (z.contiguous 8 (by decide)).symm
    let mid := patchWord s (a.physical ptr) w
    let done := patchWord mid (a.physical out) v
    change t.mem = (patchWord mid (relativeAddress (a.physical ptr) 8) v).mem at mem
    rw [dest] at mem
    have g := e.geometry
    have ok (i : Nat) (hi : i ≤ 40) (al : i % 8 = 0) : canWrite a.b (arg .linuxRV a.b i) 8 := by
      refine ⟨by decide,?_,g.argWrite hi⟩
      rw [g.argNat hi]
      have := g.slot_aligned
      omega
    have left : canWrite a.b ptr 8 := ok 16 (by decide) (by decide)
    have right : canWrite a.b out 8 := ok 24 (by decide) (by decide)
    have fr1 : ResidentFrame a.footprint s mid := resident_patchWord _ _ _ _ (by
      intro i hi
      rw [← e.writeLinear _ _ left i hi]
      exact e.writesApart _ _ left _ hi)
    have fr2 : ResidentFrame a.footprint mid done := resident_patchWord _ _ _ _ (by
      intro i hi
      rw [← e.writeLinear _ _ right i hi]
      exact e.writesApart _ _ right _ hi)
    have fr := resident_trans fr1 fr2
    have first : bytes a mid = written (bytes a s) ptr w := store_bytes (s := s) e
      (g.argFit (i := 16) (by decide)) left w
    have second : bytes a done = written (bytes a mid) out v := store_bytes (s := mid) e
      (g.argFit (i := 24) (by decide)) right v
    refine ⟨⟨ctrl,fun i hi => ?_,fun i hi => ?_⟩,?_⟩
    · rw [mem];exact fr.ram i hi
    · rw [mem];exact fr.retains i hi
    · rw [show bytes a t = bytes a done from bytes_mem_congr mem,second,first]

end Quic.FrameAck.RISCV64
