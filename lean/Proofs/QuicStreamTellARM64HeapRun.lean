import Proofs.QuicStreamDropRxARM64CalleeFrame
import Proofs.QuicStreamTellARM64HeapGrant
import Proofs.QuicStreamTellARM64HeapUnique
import Proofs.QuicHeapFreeARM64
import Proofs.QuicStreamTellHeapFacts

namespace Quic.StreamTell.ARM64
open Quic.Baseline Quic.StreamTell.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {j : NoticeSite} {slots : List (Nat × Address)}

variable {q : Request} {state : Quic.StreamTell.State} {t : Arm64.State} {es : RoomLog}

open Quic.StreamFree.Registered (wordAt)

variable {x : Segment} {xs : List Segment}

variable {inner : Load os.profile} {n count : Nat}

open Quic.HeapAlloc (Heap Block)
open Quic.HeapFree (allocatedBlock)
open Quic.TPRead.Registered (readsImage)

variable {off : Nat} {h : Heap (localBytes a.b m) a.b.extent} {block : Block}

variable {es : HeapLog}

theorem heapEarly (e : Loaded l a) (z : HeapImage a)
    (run : Quic.HeapFree.ARM64.Steps (a.b.child .heapFree) es s t) :
    ∀ ev ∈ es, ev.pc ≠ continuation (a.calls (heapSite os.profile)) := by
  induction run with
  | nil => simp
  | @next s u t d es pc step tail ih =>
    intro ev hit
    rcases List.mem_cons.mp hit with rfl|hit
    · have fit : 4*d.val < StreamFree.Registered.heapText os.profile := by
        have len : d.val < 60 := d.isLt
        cases os <;> change 4*d.val < 240 <;> omega
      have h := offset_in z.span.valid (a := a.b.child .heapFree)
        (w := StreamFree.Registered.heapText os.profile) ⟨Nat.le_refl _,Nat.le_refl _⟩ fit
      intro bad
      apply z.span.apart _ (heapResume e.geometry e.incoming.1 e.located e.link)
      rw [← bad];exact h
    · exact ih ev hit

theorem heapVerified (os : OS) :
    Equal (HeapFree.Registered.requirements (Quic.HeapFree.ARM64.registered (heapOS os))) := by
  cases os
  case linux => exact Quic.HeapFree.ARM64.linux_equal
  case macos => exact Quic.HeapFree.ARM64.macos_equal
  case windows => exact Quic.HeapFree.ARM64.windows_equal

structure HeapDone (a : Invocation os) (m : Bytes) (slots : List (Nat × Address))
    (h : Heap (localBytes a.b m) a.b.extent) (off : Nat) (s t : Arm64.State) (es : HeapLog) : Prop where
  witness : heapWitness a s t es
  seen : HeapSeen (Quic.HeapFree.ARM64.registered (heapOS os)) (heapKey os.profile a.b a.calls h off) es
  bound : es.length ≤ 2400
  bank : Installed os.profile a.b (freedMemory a.b h off) (bytes t.mem) slots
  frame : Framed a t
  sp : t.sp = s.sp
  live : t.status = .Running
  regs : ∀ r : BitVec 5, 18 ≤ r.toNat → t.regs.read r = s.regs.read r
  ambient : t.vregs = s.vregs

theorem AtHeap.execute (k : AtHeap a m slots off s) (e : Loaded l a) (z : HeapImage a)
    (pick : allocatedBlock h off = some block) :
    ∃ es t, HeapDone a m slots h off s t es := by
  have ready := k.granted e z pick
  let load := heapLoad os (a.calls (heapSite os.profile))
  have granted : Quic.HeapFree.ARM64.LoadedEntry load (k.child e h) := by cases os <;> exact ready
  have place : load.actualEntry = (a.calls (heapSite os.profile)).actualEntry := by cases os <;> rfl
  have resume : HeapFree.Registered.returnPC load = continuation (a.calls (heapSite os.profile)) := by
    cases os <;> rfl
  obtain ⟨es,t,run,result,abi,bound,scope⟩ :=
    heapFacts (heapVerified os) (l := load) (s := k.child e h) granted
  have raw : Quic.HeapFree.ARM64.Steps load.actualEntry es s t := run.1
  have pc : t.pc = continuation (a.calls (heapSite os.profile)) := abi.1.trans resume
  have out : (bytes t.mem) = HeapFree.Registered.outputBytes (bytes s.mem)
      (Quic.HeapFree.ARM64.buffers load.actualEntry (k.child e h)) (k.child e h).heap := result
  have key : HeapFree.Registered.publicKey (bytes s.mem)
      (Quic.HeapFree.ARM64.buffers load.actualEntry (k.child e h)) (k.child e h).heap =
      heapKey os.profile a.b a.calls h off := by rw [place];exact k.key e
  rw [place] at raw out
  rw [heapTarget e.located] at raw
  have wit : heapWitness a s t es :=
    ⟨⟨raw,heapEarly e z raw,pc⟩,k.child e h,rfl,rfl,ready,run⟩
  have seen : HeapSeen (Quic.HeapFree.ARM64.registered (heapOS os)) (heapKey os.profile a.b a.calls h off) es :=
    ⟨load,k.child e h,t,granted,run,key⟩
  have frame : Framed a t := by
    apply k.launched.frame.extend
    have arg : Quic.HeapFree.ARM64.buffers load.actualEntry (k.child e h) =
        heapArgs os.profile a.b a.calls := by rw [place];exact k.args e
    have access : ∀ ev ∈ es, HeapFree.Registered.permitted
        (Quic.HeapFree.ARM64.buffers load.actualEntry (k.child e h)) Quic.HeapFree.ARM64.image.length 0 ev := scope
    rw [arg] at access
    have lease := ready.leases
    rw [k.args e] at lease
    have keep := StreamDropRx.ARM64.callee_memory (p := heapArgs os.profile a.b a.calls)
      raw (k.image z) lease access
    exact ⟨fun v away => keep.outside v (fun hit => away (.inl hit)),keep.perm,keep.readable⟩
  exact ⟨es,t,wit,seen,bound,k.output e out,frame,abi.2.1,abi.2.2.1,abi.2.2.2.1,abi.2.2.2.2⟩

theorem AtHeap.run (k : AtHeap a m slots off s) (e : Loaded l a) (z : HeapImage a)
    (pick : allocatedBlock h off = some block) (rest : Children Arm64.State) :
    ∃ es t, Route engine os.profile a.b (heapChildren a rest)
      [.nested .heapFree (.inl es)] s t ∧ HeapDone a m slots h off s t es := by
  obtain ⟨es,t,done⟩ := k.execute e z pick
  have replay : heapRun a s t := ⟨es,done.witness.1⟩
  exact ⟨es,t,.call .heapFree (Call.releaseBlock.present _) (congrArg some k.launched.pc)
    replay done.witness (fun _ other => heapUnique replay other),done⟩

end Quic.StreamTell.ARM64
