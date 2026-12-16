import Proofs.QuicHandshakeCompleteX86Test

namespace Quic.HandshakeComplete.Machine.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.HandshakeComplete.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

open Quic.HeapFree.X86_64 (ambient)

variable {os : OS} {a : Invocation os} {l : Load os.profile} {d : Children l} {s t : Cpu}

def selectTrace (a : Invocation os) : List Event :=
  let p := buffers a
  [⟨addr p.entry 48,2,[]⟩] ++
  if Server a then [⟨addr p.entry 50,5,[(.read,connection a + 72,8),(.write,connection a + 72,8)]⟩] else []

structure Direct (a : Invocation os) (s : Cpu) : Prop extends Control a s where
  pc : AtSite a s 79
  view : View (buffers a) (arena a s) (activate (arena a a.initial) (index a))

structure Routing (a : Invocation os) (s : Cpu) : Prop where
  onServer : Server a → Prepared a s
  onClient : ¬ Server a → Direct a s

theorem select_run (e : Loaded l a) (h : Tested a s) :
    ∃ t, Steps (buffers a).entry (selectTrace a) s t ∧
      Routing a t := by
  let p := buffers a
  let u := scalar p.entry s 48
  have image := h.image e
  have code := canonical_code e
  have path := scalarStep (s := s) 48 (by decide) image h.pc h.running code
    (fun bad => False.elim ((by decide : 48 ≠ 87) bad)) (.stop u)
  have c : Control a u := ⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩
  have v : View p (arena a u) (pending (arena a a.initial) (index a)) := h.view
  by_cases srv : Server a
  · have next : AtSite a u 50 := by
      change addr p.entry (if s.flags.zf then 79 else 50) = _
      rw [h.zero,if_neg (by simpa using (as_server a).mp srv)]
    let t := scalar p.entry u 50
    have extra := scalarStep (s := u) 50 (by decide) (c.image e) next c.running code
      (fun bad => False.elim ((by decide : 50 ≠ 87) bad)) (.stop t)
    have f : Field p (connection a + 72) (index a + 72) := conn_field a 72 (by decide) (by decide)
    have fv := prior_word v e f
    rw [pending_flags] at fv
    have ptr : u.regs.rbx = connection a := h.connPtr
    have mem : t.mem = u.mem.writeSize .q (connection a + 72) ((flags a ||| 18) ||| 72) := by
      change u.mem.writeSize .q (u.regs.rbx + 72) (u.mem.readSize .q (u.regs.rbx + 72) ||| 72) = _
      rw [ptr,fv]; rfl
    obtain ⟨ctrl,view⟩ := Control.store c e v f ((flags a ||| 18) ||| 72) mem c.running c.sp c.fixed
    refine ⟨t,?_,?_⟩
    · simpa only [selectTrace,if_pos srv,observe,ptr] using path.append extra
    · refine ⟨fun _ => ?_,fun h => False.elim (h srv)⟩
      refine ⟨ctrl,rfl,h.base,h.request,?_⟩
      rw [← pending_server srv]
      exact view
  · have next : AtSite a u 79 := by
      change addr p.entry (if s.flags.zf then 79 else 50) = _
      have zero : role a = 0 := Classical.byContradiction fun ne => srv ((as_server a).mpr ne)
      rw [h.zero,if_pos (by simpa using zero)]
    rw [pending_client srv] at v
    refine ⟨u,?_,?_⟩
    · simpa only [selectTrace,if_neg srv,observe,List.append_nil] using path
    · refine ⟨fun h => False.elim (srv h),fun _ => ?_⟩;exact ⟨c,next,v⟩

end Quic.HandshakeComplete.Machine.X86_64
