import Proofs.QuicStreamTellX86HeapGrant
import Proofs.QuicStreamTellX86HeapUnique
import Proofs.QuicHeapFreeX86
import Proofs.QuicStreamTellHeapFacts

namespace Quic.StreamTell.X86_64
open X86
open Quic.Baseline Quic.StreamTell.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {j : NoticeSite} {slots : List (Nat × Address)}

variable {q : Request} {state : Quic.StreamTell.State} {t : Cpu} {es : RoomLog}

open Quic.StreamFree.Registered (wordAt)

variable {x : Segment} {xs : List Segment}

variable {inner : Load os.profile} {n count : Nat}

open Quic.HeapAlloc (Heap Block)
open Quic.HeapFree (allocatedBlock)
open Quic.TPRead.Registered (readsImage)

variable {off : Nat} {h : Heap (localBytes a.b m) a.b.extent} {block : Block}

variable {es : HeapLog}

theorem heapEarly (e : Loaded l a) (z : HeapImage a)
    (run : Quic.HeapFree.X86_64.Steps (a.b.child .heapFree) es s t) :
    ∀ ev ∈ es, ev.pc ≠ continuation (a.calls (heapSite os.profile)) := by
  induction run with
  | nil => simp
  | @next s t d ins es site pc live fetch tail ih =>
    intro ev hit
    rcases List.mem_cons.mp hit with rfl|hit
    · have fit : d < StreamFree.Registered.heapText os.profile := by
        cases os <;> exact Quic.HeapFree.X86_64.site_bound site
      have h := offset_in z.span.valid (a := a.b.child .heapFree)
        (w := StreamFree.Registered.heapText os.profile) ⟨Nat.le_refl _,Nat.le_refl _⟩ fit
      intro bad
      apply z.span.apart _ (heapResume e.geometry e.incoming.1 e.located e.link)
      rw [← bad];exact h
    · exact ih ev hit

theorem heapVerified (os : OS) :
    Equal (HeapFree.Registered.requirements (Quic.HeapFree.X86_64.registered (heapOS os))) := by
  cases os
  case linux => exact Quic.HeapFree.X86_64.linux_equal
  case macos => exact Quic.HeapFree.X86_64.macos_equal
  case windows => exact Quic.HeapFree.X86_64.windows_equal

structure HeapDone (a : Invocation os) (m : Bytes) (slots : List (Nat × Address))
    (h : Heap (localBytes a.b m) a.b.extent) (off : Nat) (s t : Cpu) (es : HeapLog) : Prop where
  witness : heapWitness a s t es
  seen : HeapSeen (Quic.HeapFree.X86_64.registered (heapOS os)) (heapKey os.profile a.b a.calls h off) es
  bound : es.length ≤ 2400
  bank : Installed os.profile a.b (freedMemory a.b h off) (bytes t.mem) slots
  frame : Framed a t
  sp : t.regs.rsp = s.regs.rsp + 8
  live : t.ms = none
  regs : ∀ r, Quic.HeapFree.X86_64.preserved r → t.regs.get r = s.regs.get r
  ambient : Quic.HeapFree.X86_64.ambient t = Quic.HeapFree.X86_64.ambient s

theorem AtHeap.execute (k : AtHeap a m slots off s) (e : Loaded l a) (z : HeapImage a)
    (pick : allocatedBlock h off = some block) :
    ∃ es t, HeapDone a m slots h off s t es := by
  have ready := k.granted e z pick
  let load := heapLoad os (a.calls (heapSite os.profile))
  have granted : Quic.HeapFree.X86_64.LoadedEntry load (k.child e h) := by cases os <;> exact ready
  have place : load.actualEntry = (a.calls (heapSite os.profile)).actualEntry := by cases os <;> rfl
  have resume : HeapFree.Registered.returnPC load = continuation (a.calls (heapSite os.profile)) := by
    cases os <;> rfl
  obtain ⟨es,t,run,result,abi,bound,scope⟩ :=
    heapFacts (heapVerified os) (l := load) (s := k.child e h) granted
  have raw : Quic.HeapFree.X86_64.Steps load.actualEntry es s t := run.1
  have pc : t.rip = continuation (a.calls (heapSite os.profile)) := abi.1.trans resume
  have out : (bytes t.mem) = HeapFree.Registered.outputBytes (bytes s.mem)
      (Quic.HeapFree.X86_64.buffers load.actualEntry (k.child e h)) (k.child e h).heap := result
  have key : HeapFree.Registered.publicKey (bytes s.mem)
      (Quic.HeapFree.X86_64.buffers load.actualEntry (k.child e h)) (k.child e h).heap =
      heapKey os.profile a.b a.calls h off := by rw [place];exact k.key e
  rw [place] at raw out
  rw [heapTarget e.located] at raw
  have wit : heapWitness a s t es :=
    ⟨⟨raw,heapEarly e z raw,pc⟩,k.child e h,rfl,rfl,rfl,rfl,rfl,ready,run⟩
  have seen : HeapSeen (Quic.HeapFree.X86_64.registered (heapOS os)) (heapKey os.profile a.b a.calls h off) es :=
    ⟨load,k.child e h,t,granted,run,key⟩
  have frame : Framed a t := by
    apply k.launched.frame.extend
    intro v away
    have eq := congrFun out v.toNat
    rw [HeapFree.Registered.outputBytes,if_neg] at eq
    · exact congrArg UInt8.toBitVec
        ((Quic.StreamAdvance.X86_64.bytes_address t.mem _).symm.trans
          (eq.trans (Quic.StreamAdvance.X86_64.bytes_address s.mem _)))
    · change ¬ (s.regs.rdi.toNat ≤ v.toNat ∧ v.toNat < s.regs.rdi.toNat+a.b.extent)
      rw [k.arena]
      exact fun hit => away (.inl hit)
  exact ⟨es,t,wit,seen,bound,k.output e out,frame,abi.2.1,abi.2.2.1,abi.2.2.2.1,abi.2.2.2.2⟩

theorem AtHeap.run (k : AtHeap a m slots off s) (e : Loaded l a) (z : HeapImage a)
    (pick : allocatedBlock h off = some block) (rest : Children Cpu) :
    ∃ es t, Route engine os.profile a.b (heapChildren a rest)
      [.nested .heapFree (.inl es)] s t ∧ HeapDone a m slots h off s t es := by
  obtain ⟨es,t,done⟩ := k.execute e z pick
  have replay : heapRun a s t := ⟨es,done.witness.1⟩
  exact ⟨es,t,.call .heapFree (Call.releaseBlock.present _) (congrArg some k.launched.pc)
    replay done.witness (fun _ other => heapUnique replay other),done⟩

end Quic.StreamTell.X86_64
