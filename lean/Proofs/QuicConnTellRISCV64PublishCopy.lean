import Proofs.QuicConnTellRISCV64CopyBack
import Proofs.QuicConnTellMoved

noncomputable section
namespace Quic.ConnTell.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.ConnTell.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 16000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes} {n : Nat} {record : Address} {q : Move} {slots : List (Nat × Address)}

structure CopyArgs (l : Load .linuxRV) (a : Invocation) (q : Move) (n : Nat) (s : RAMMachine) : Prop where
  active : Active l a s (callOffset (copyCall q.key))
  destination : HasWord s 10 q.dst
  source : HasWord s 11 q.src
  size : HasWord s 12 (cell .linuxRV a.b (countSlot .linuxRV))

def copySlots (a : Invocation) (n : Nat) (slots : List (Nat × Address)) :=
  (countSlot .linuxRV,BitVec.ofNat 64 n)::slots

theorem CopyArgs.entry (h : CopyArgs l a q n s) (e : Loaded l a) (room : PayloadRoom a.b q n) :
    let u := callStep l.actualEntry (callOffset (copyCall q.key)) (a.b.child .copy) s
    Launched a m (copySlots a n slots) (copyCall q.key) u → AtCopy a q n u := by
  intro u k
  have ret := k.link
  rw [resume_eq e,copyIndex] at ret
  have pc := k.pc
  rw [copyKind] at pc
  exact ⟨k.frame,room,k.bank.value _ _ List.mem_cons_self,pc,k.sp,
    h.destination.callKeep (by decide),h.source.callKeep (by decide),h.size.callKeep (by decide),ret⟩

def copyLog (a : Invocation) (rest : Children RAMMachine) (q : Move) (n : Nat) :
    List (Observation (copyChildren a rest).Log) :=
  [.step (callEvent a.b (copyCall q.key)),.nested .copy (.inl (copyEvents a q n))]

theorem publishCopy (e : Loaded l a) (z : CopyImage a) (rest : Children RAMMachine)
    (h : CopyArgs l a q n s) (room : PayloadRoom a.b q n)
    (bank : Installed .linuxRV a.b m (bytes a s) (copySlots a n slots))
    (ptr : HasWord s 18 record) :
    ∃ t, Route engine .linuxRV a.b (copyChildren a rest) (copyLog a rest q n) s t ∧
      Active l a t (callOffset (copyCall q.key) + 4) ∧
      Installed .linuxRV a.b (copiedBytes q n m) (bytes a t) (copySlots a n slots) ∧
      HasWord t 18 record ∧
      (copyEvents a q n).length ≤ 7*n + 9 := by
  obtain ⟨path,launched⟩ := launch (copyCall q.key) e h.active bank (by rw [copyKind];exact z.aligned)
  rw [copyKind] at launched path
  have admitted := h.entry e room launched
  obtain ⟨t,run,done⟩ := admitted.run e z rest
  obtain ⟨act,final,h1⟩ := copyBack e h.active ptr admitted done launched.bank
  exact ⟨t,(Route.block path (callScope e (copyCall q.key))).append run,act,final,h1,done.bound⟩

end Quic.ConnTell.RISCV64
