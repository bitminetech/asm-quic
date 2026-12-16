import Proofs.QuicConfirmX86FreeReturn

namespace Quic.Confirm.Machine.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.Confirm.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

open Quic.HeapFree.X86_64 (ambient)

variable {os : OS} {a : Invocation os} {l : Load os.profile} {d : Children l} {s t : Cpu}

set_option maxHeartbeats 560000

structure Dropped (a : Invocation os) (s : Cpu) : Prop extends Control a s where
  pc : AtSite a s 44
  connPtr : s.regs.rbx = connection a
  savedBase : s.regs.rbp = (buffers a).state

theorem Submitted.resumed (h : Submitted a s) {z : DiscardPlacement d}
    {log : DiscardSpace.Machine.X86_64.History}
    (eff : DiscardEffect a z a.input.toLoan s log t) : Dropped a t := by
  obtain ⟨i,y,heap,ready,done⟩ := eff.trace
  have r := done.abi
  refine ⟨eff.back,eff.pc,?_,?_⟩
  · exact (r.regs .rbx (by simp [HeapFree.X86_64.preserved])).trans h.connPtr
  · exact (r.regs .rbp (by simp [HeapFree.X86_64.preserved])).trans h.savedBase

def tlsValue (a : Invocation os) (s : Cpu) := RangesAdd.readWord (arena a s) (index a+2032)

theorem tlsField (a : Invocation os) : Field (buffers a) (connection a+2032) (index a+2032) :=
  Input.connField (mem := bytes a.initial.mem) (p := buffers a) a.input 2032 (by decide) (by decide)

theorem freeValue (e : Loaded l a) (s : Cpu) :
    freePayload a s = (getLocal (buffers a) s.mem 32).toNat := by
  let p := buffers a
  have slotEq : p.freeArg os.profile = localWord p 32 := by cases os <;> rfl
  unfold freePayload
  rw [show (buffers a).freeArg os.profile = _ from slotEq]
  have valid : (localWord p 32).toNat + 8 ≤ 2^64 := by rw [← slotEq];exact e.geometry.free_valid
  exact Quic.HeapFree.X86_64.le64 s.mem _ valid

def freeTrace (a : Invocation os) : List Event :=
  let p := buffers a
  [⟨addr p.entry 44,7,[(.read,connection a + 2032,8)]⟩,⟨addr p.entry 51,5,[(.write,frame p + 32,8)]⟩,
   ⟨addr p.entry 56,5,[]⟩,⟨addr p.entry 61,3,[]⟩,callEvent p .tls]

theorem free_run (e : Loaded l a) (targets : ∀ k, canonical (childEntry (buffers a) k) = true) (h : Dropped a s) :
    ∃ t, Steps (buffers a).entry (freeTrace a) s t ∧ FreeStart a t ∧
      View (buffers a) (arena a t) (arena a s) ∧
      freePayload a t = DropSpaceRecords.readWord (arena a s) (index a+2032) := by
  let p := buffers a
  have image := h.image e
  have eq := prior_word (s := s) (orig := arena a s) (fun _ _ => rfl) e (tlsField a)
  let u1 := scalar p.entry s 44
  let u2 := scalar p.entry u1 51
  let u3 := scalar p.entry u2 56
  let t := scalar p.entry u3 61
  have code := canonical_code e
  have mem : t.mem = putLocal p s.mem 32 (tlsValue a s) := by
    change s.mem.writeSize .q (s.regs.rsp + 32) (s.mem.readSize .q (s.regs.rbx + 2032)) = _
    rw [h.connPtr,eq,h.sp];rfl
  obtain ⟨ctrl,v,word⟩ := Control.localStore e h.toControl (m := arena a s) (fun _ _ => rfl)
    32 (by decide) (tlsValue a s) mem h.running h.sp h.fixed
  have path := scalarStep (s := s) 44 (by decide) image h.pc h.running code (fun bad => False.elim ((by decide : 44 ≠ 88) bad))
    (scalarStep (s := u1) 51 (by decide) image rfl h.running code (fun bad => False.elim ((by decide : 51 ≠ 88) bad))
    (scalarStep (s := u2) 56 (by decide) (ctrl.image e) rfl h.running code (fun bad => False.elim ((by decide : 56 ≠ 88) bad))
    (scalarStep (s := u3) 61 (by decide) (ctrl.image e) rfl h.running code (fun bad => False.elim ((by decide : 61 ≠ 88) bad))
    (.stop t))))
  obtain ⟨go,arrived,view⟩ := launch_site e targets ctrl .tls rfl
  refine ⟨launch p .tls t,?_,⟨arrived,h.connPtr,h.savedBase,?_⟩,View.trans view v,?_⟩
  · have sp : u1.regs.rsp = frame p := h.sp
    simpa only [freeTrace,observe,h.connPtr,sp] using path.append go
  · change s.regs.rsp + 32 = _
    rw [h.sp]; cases os <;> rfl
  · rw [freeValue e]
    have out := (pushed_keep p t.mem (linkPC p .tls) (i := 32) (by decide)).trans word
    exact (congrArg BitVec.toNat out).trans (StreamAdvance.wordNat _ _)

end Quic.Confirm.Machine.X86_64
