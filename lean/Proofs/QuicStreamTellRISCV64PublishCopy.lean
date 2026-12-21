import Proofs.QuicStreamTellRISCV64CopySetup
import Proofs.QuicStreamTellMoved

noncomputable section
namespace Quic.StreamTell.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamTell.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 16000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes} {n count : Nat} {x : Segment} {off ptr : Address} {q : Move}

theorem CopyArgs.entry (h : CopyArgs l a q n s) (e : Loaded l a) (room : PayloadRoom a.b q n) :
    let u := callStep l.actualEntry (callOffset .moveData) (a.b.child .copy) s
    Launched a m (copySlots a n) .moveData u → AtCopy a q n u := by
  intro u k
  have ret := k.link
  rw [resume_eq e] at ret
  exact ⟨k.frame,room,k.bank.value _ _ List.mem_cons_self,k.pc,k.sp,
    h.destination.callKeep (by decide),h.source.callKeep (by decide),h.size.callKeep (by decide),ret⟩

def copyLog (a : Invocation) (rest : Children RAMMachine) (q : Move) (n : Nat) :
    List (Observation (copyChildren a rest).Log) :=
  [.step (callEvent a.b .moveData),.nested .copy (.inl (copyEvents a q n))]

theorem publishCopy (e : Loaded l a) (z : CopyImage a) (rest : Children RAMMachine)
    (h : CopyArgs l a q n s) (room : PayloadRoom a.b q n)
    (bank : Installed .linuxRV a.b m (bytes a s) (copySlots a n))
    (head : HeadReg s off) (base : BlockReg s ptr) :
    ∃ t, Route engine .linuxRV a.b (copyChildren a rest) (copyLog a rest q n) s t ∧
      Active l a t (callOffset .moveData + 4) ∧
      Installed .linuxRV a.b (copiedBytes q n m) (bytes a t) (copySlots a n) ∧
      HeadReg t off ∧ BlockReg t ptr ∧ Selected t n ∧
      (copyEvents a q n).length ≤ 7*n + 9 := by
  obtain ⟨path,launched⟩ := launch .moveData e h.active bank z.aligned
  have admitted := h.entry e room launched
  obtain ⟨t,run,done⟩ := admitted.run e z rest
  obtain ⟨act,final,h1,b1,n1⟩ := copyBack e h.active head base h.selected admitted done launched.bank
  exact ⟨t,(Route.block path (callScope e .moveData)).append run,act,final,h1,b1,n1,done.bound⟩

end Quic.StreamTell.RISCV64
