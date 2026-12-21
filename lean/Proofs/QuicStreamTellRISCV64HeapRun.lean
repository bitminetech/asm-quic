import Proofs.QuicStreamTellRISCV64HeapGrant
import Proofs.QuicStreamTellRISCV64HeapUnique
import Proofs.QuicHeapFreeRISCV64
import Proofs.QuicStreamTellHeapFacts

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
variable {m : Bytes}

variable {j : NoticeSite} {slots : List (Nat × Address)}

variable {q : Request} {state : Quic.StreamTell.State} {t : RAMMachine} {es : RoomLog}

open Quic.StreamFree.Registered (wordAt)

variable {x : Segment} {xs : List Segment}

variable {inner : Load .linuxRV} {n count : Nat}

open Quic.HeapAlloc (Heap Block)
open Quic.HeapFree (allocatedBlock)
open Quic.TPRead.Registered (readsImage)

variable {off : Nat} {h : Heap (localBytes a.b m) a.b.extent} {block : Block}

open Quic.Baseline (Equal)
variable {es : HeapLog}

theorem heapEarly (e : Loaded l a) (z : HeapImage a)
    (run : Quic.HeapFree.RISCV64.Steps (a.b.child .heapFree) es s t) :
    ∀ ev ∈ es, ev.pc ≠ continuation (a.calls (heapSite .linuxRV)) := by
  induction run with
  | nil => simp
  | @next s u t d es site pc step tail ih =>
    intro ev hit
    rcases List.mem_cons.mp hit with rfl|hit
    · have fit : d < StreamFree.Registered.heapText .linuxRV := by
        have := Quic.HeapFree.RISCV64.site_bound site;change d < 196;omega
      have h := offset_in z.span.valid (a := a.b.child .heapFree)
        (w := StreamFree.Registered.heapText .linuxRV) ⟨Nat.le_refl _,Nat.le_refl _⟩ fit
      intro bad
      apply z.span.apart _ (heapResume e.geometry e.incoming.1 e.located e.link)
      rw [← bad];exact h
    · exact ih ev hit

theorem heapVerified :
    Equal (HeapFree.Registered.requirements (Quic.HeapFree.RISCV64.registered)) := by
  exact Quic.HeapFree.RISCV64.linux_equal

structure HeapDone (a : Invocation) (m : Bytes) (slots : List (Nat × Address))
    (h : Heap (localBytes a.b m) a.b.extent) (off : Nat) (s t : RAMMachine) (es : HeapLog) : Prop where
  witness : heapWitness a s t es
  seen : HeapSeen (Quic.HeapFree.RISCV64.registered) (heapKey .linuxRV a.b a.calls h off) es
  bound : es.length ≤ 2400
  bank : Installed .linuxRV a.b (freedMemory a.b h off) (bytes a t) slots
  frame : ResidentFrame a.footprint s t

theorem AtHeap.execute (k : AtHeap a m slots off s) (e : Loaded l a) (z : HeapImage a)
    (pick : allocatedBlock h off = some block) :
    ∃ es t, HeapDone a m slots h off s t es := by
  have ready := k.granted e z pick
  obtain ⟨es,⟨view,t⟩,run,result,abi,bound,scope⟩ :=
    heapFacts heapVerified (l := (a.calls (heapSite .linuxRV))) (s := k.child e h) ready
  have eq : view = k.child e h := run.1
  subst view
  have raw : Quic.HeapFree.RISCV64.Steps (a.calls (heapSite .linuxRV)).actualEntry es s t := run.2.1
  rw [heapTarget e.located] at raw
  have wit : heapWitness a s t es :=
    ⟨⟨raw,heapEarly e z raw,abi.1⟩,k.child e h,rfl,rfl,rfl,rfl,ready,run⟩
  have seen : HeapSeen (Quic.HeapFree.RISCV64.registered) (heapKey .linuxRV a.b a.calls h off) es :=
    ⟨(a.calls (heapSite .linuxRV)),k.child e h,(k.child e h,t),ready,run,k.key e⟩
  exact ⟨es,t,wit,seen,bound,k.output e result,abi.2.2⟩

theorem AtHeap.run (k : AtHeap a m slots off s) (e : Loaded l a) (z : HeapImage a)
    (pick : allocatedBlock h off = some block) (rest : Children RAMMachine) :
    ∃ es t, Route engine .linuxRV a.b (heapChildren a rest)
      [.nested .heapFree (.inl es)] s t ∧ HeapDone a m slots h off s t es := by
  obtain ⟨es,t,done⟩ := k.execute e z pick
  have replay : heapRun a s t := ⟨es,done.witness.1⟩
  exact ⟨es,t,.call .heapFree (Call.releaseBlock.present _) k.launched.pc
    replay done.witness (fun _ other => heapUnique replay other),done⟩

end Quic.StreamTell.RISCV64
