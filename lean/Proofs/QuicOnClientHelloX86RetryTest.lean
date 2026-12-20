import Proofs.QuicOnClientHelloX86Selected

namespace Quic.OnClientHello.X86_64
open X86
open Quic.Baseline Quic.OnClientHello.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.X86_64 (read_word)
variable {s : Cpu}

open Quic.TPRead (Wire)
variable {q : Offers} {mark cur : Address} {payload xs : Wire}

def retryTestLog (b : Buffers) : List Event :=
  [⟨b.entry+2389,5,[(.read,b.tls+16,8)]⟩,
   ⟨b.entry+2394,2,[]⟩]

theorem retryTestScope (e : Loaded l a) : Scoped os.profile a.b (retryTestLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 2389)
    (by rw [size os];decide) (by decide) (singleAccess (x := (.read,a.b.tls+16,8))
      (show reads os.profile a.b (a.b.tls+16) 8 from
        .inr (.inr (.inr (.inr (g.sessionWord (d := 16) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 2394)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem retryTest (e : Loaded l a) (c : Children Cpu)
    (h : FlagsAt a s 2389 q mark) :
    ∃ t, Route engine os.profile a.b c ((retryTestLog a.b).map Observation.step) s t ∧
      FlagsAt a t (if sentRetry a.b (bytes a.initial.mem) then 2471 else 2396) q mark := by
  have g := h.scan
  have f := g.exit
  have fit := e.geometry.sessionWord (d := 16) (by decide)
  have valid := subvalid e.geometry.session fit
  rw [g.outside.retry e.geometry]
  have data : s.mem.readSize .q (s.regs.rbp+16) = wordAt (bytes s.mem) (a.b.tls+16) := by
    rw [g.tls]
    exact read_word _ _ valid
  have p0 : s.rip = a.b.entry + 2389 := f.pc
  let u := inst2389 s
  have r0 := at_inst2389 e f.frame f.live p0
  have p1 : u.rip = a.b.entry + 2394 := by
    change s.rip+5 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst2394 (s := u) e f.frame f.live p1
  have path : Path engine os.profile a.b (retryTestLog a.b) s (inst2394 u) := by
    unfold retryTestLog
    rw [← g.tls]
    simpa [observe,Ea.addr,Ea.offset,Size.bytes,Regs.get,p0,p1] using r0.append r1
  have run := Route.block (c := c) path (retryTestScope e)
  have flag : Cc.ne.eval u.flags = decide (wordAt (bytes s.mem) (a.b.tls+16) ≠ 0) := by
    change Cc.ne.eval (Flags.sub .q (s.mem.readSize .q (s.regs.rbp+16)) 0 s.flags) = _
    rw [different,data]
  simp only [inst2394,flag,decide_eq_true_eq,bne_iff_ne] at run ⊢
  by_cases yes : wordAt (bytes s.mem) (a.b.tls+16) = 0
  · simp only [yes,ne_eq,not_true_eq_false,if_true,if_false] at run ⊢
    have target : u.rip + 2 = a.b.entry + 2396 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,
      g.conn,g.limit,g.work,g.tls,g.base,g.key,g.group,g.flags,g.direction,g.params⟩,h.bits⟩⟩
  · simp only [if_neg yes,if_pos yes] at run ⊢
    have target : u.rip + 2 + 75 = a.b.entry + 2471 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+2471) = true :=
      (e.executable _ (e.geometry.site (d := 2471) (by rw [size os];decide))).2
    rw [target,Cpu.setRipChecked,if_pos canon] at run
    exact ⟨_,run,⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,
      g.conn,g.limit,g.work,g.tls,g.base,g.key,g.group,g.flags,g.direction,g.params⟩,h.bits⟩⟩

end Quic.OnClientHello.X86_64
