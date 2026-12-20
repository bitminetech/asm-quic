import Proofs.QuicOnEEARM64RepeatALPN

namespace Quic.OnEE.ARM64
open Quic.Baseline Quic.OnEE.Registered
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
variable {q : Pending} {mark cur : Address} {xs : Wire}

def approveLog (b : Buffers) : List Event :=
  [⟨b.entry+424,4,[]⟩,
   ⟨b.entry+428,4,[]⟩]

theorem approveScope (e : Loaded l a) : Scoped os.profile a.b (approveLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 424)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 428)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem approve (e : Loaded l a) (c : Children Arm64.State)
    (h : LoopAt a s 424 cur xs q mark) (fresh : q.negotiated = false) :
    ∃ t, Route engine os.profile a.b c ((approveLog a.b).map Observation.step) s t ∧
      LoopAt a t 132 cur xs {q with negotiated := true} mark := by
  have g := h.scan
  have f := g.exit
  have flag : indicators {q with negotiated := true} = indicators q ||| 1 := by
    simp only [indicators,fresh]
    cases q.params.isSome <;> decide
  have p0 : s.pc = a.b.entry+424 := f.pc
  let u := inst424 s
  have r0 := at_inst424 e f.frame f.live p0
  have p1 : u.pc = a.b.entry+428 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst428 (s := u) e f.frame f.live p1
  have path : Path engine os.profile a.b (approveLog a.b) s (inst428 u) := r0.append r1
  have back : (inst428 u).pc = a.b.entry+132 := by
    change u.pc+(-296) = _
    rw [p1,BitVec.add_assoc];rfl
  have flags : reg (inst428 u) 23 = indicators {q with negotiated := true} := by
    change reg s 23 ||| 1 = _
    rw [g.flags,flag]
  refine ⟨_,.block path (approveScope e),⟨⟨f.frame,f.live,back,f.sp,f.ambient,f.bank⟩,
    g.outside,g.deferred,g.conn,g.limit,g.work,flags,?_⟩,h.input,h.cursor⟩
  intro data eq
  exact g.params _ eq

end Quic.OnEE.ARM64
