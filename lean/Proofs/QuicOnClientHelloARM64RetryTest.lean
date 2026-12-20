import Proofs.QuicOnClientHelloARM64Selected

namespace Quic.OnClientHello.ARM64
open Quic.Baseline Quic.OnClientHello.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.ARM64 (read_word)
variable {s : Arm64.State}

open Quic.TPRead (Wire)
open Arm64
variable {q : Offers} {mark cur : Address} {payload xs : Wire}

def retryTestLog (b : Buffers) : List Event :=
  [⟨b.entry+1916,4,[(.read,b.tls+16,8)]⟩,
   ⟨b.entry+1920,4,[]⟩]

theorem retryTestScope (e : Loaded l a) : Scoped os.profile a.b (retryTestLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1916)
    (by rw [size os];decide) (by decide) (singleAccess (x := (.read,a.b.tls+16,8))
      (show reads os.profile a.b (a.b.tls+16) 8 from
        .inr (.inr (.inr (.inr (g.sessionWord (d := 16) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 1920)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem retryTest (e : Loaded l a) (c : Children Arm64.State)
    (h : FlagsAt a s 1916 q mark) :
    ∃ t, Route engine os.profile a.b c ((retryTestLog a.b).map Observation.step) s t ∧
      FlagsAt a t (if sentRetry a.b (bytes a.initial.mem) then 1980 else 1924) q mark := by
  have g := h.scan
  have f := g.exit
  have fit := e.geometry.sessionWord (d := 16) (by decide)
  have valid := subvalid e.geometry.session fit
  rw [g.outside.retry e.geometry]
  have data : s.mem.read64 (reg s 20+16) = wordAt (bytes s.mem) (a.b.tls+16) := by
    rw [g.tls]
    exact read_word _ _ valid
  have p0 : s.pc = a.b.entry + 1916 := f.pc
  let u := inst1916 s
  have r0 := at_inst1916 e f.frame f.live p0
    (Framed.read e f.frame _ _ (by rw [g.tls];exact .inr (.inr (.inr (.inr fit)))) )
  have p1 : u.pc = a.b.entry + 1920 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst1920 (s := u) e f.frame f.live p1
  have path : Path engine os.profile a.b (retryTestLog a.b) s (inst1920 u) := by
    unfold retryTestLog
    rw [← g.tls]
    exact r0.append r1
  have run := Route.block (c := c) path (retryTestScope e)
  have flag : reg u 9 = wordAt (bytes s.mem) (a.b.tls+16) := data
  simp only [inst1920,flag,bne_iff_ne] at run ⊢
  by_cases yes : wordAt (bytes s.mem) (a.b.tls+16) = 0
  · simp only [yes,ne_eq,not_true_eq_false,if_true,if_false] at run ⊢
    have target : u.pc + 4 = a.b.entry + 1924 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,
      g.conn,g.limit,g.work,g.tls,g.base,g.key,g.group,g.flags,g.params⟩⟩⟩
  · simp only [if_neg yes,if_pos yes] at run ⊢
    have target : u.pc + 60 = a.b.entry + 1980 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,
      g.conn,g.limit,g.work,g.tls,g.base,g.key,g.group,g.flags,g.params⟩⟩⟩

end Quic.OnClientHello.ARM64
