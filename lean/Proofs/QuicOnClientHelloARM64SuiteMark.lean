import Proofs.QuicOnClientHelloARM64SuiteCompare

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

open Quic.OnEE (word_read)

variable {cur last mask : Address} {xs ys : Wire}

open Arm64

def markLog (b : Buffers) : List Event :=
  [⟨b.entry+412,4,[]⟩,
   ⟨b.entry+416,4,[]⟩]

theorem markScope (e : Loaded l a) : Scoped os.profile a.b (markLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 412)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 416)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem markSuite (e : Loaded l a) (c : Children Arm64.State)
    (h : SuiteAt a s cur last xs ys mask 412) :
    ∃ t, Route engine os.profile a.b c ((markLog a.b).map Observation.step) s t ∧
      SuiteAt a t cur last xs ys (mask ||| 2) 312 := by
  have f := h.exit
  have p0 := f.pc
  have r0 := at_inst412 (s := s) e f.frame f.live p0
  let u := inst412 s
  have p1 : u.pc = a.b.entry + 416 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst416 (s := u) e f.frame f.live p1
  have path : Path engine os.profile a.b (markLog a.b) s (inst416 u) := r0.append r1
  have pc : (inst416 u).pc = a.b.entry + 312 := by
    change u.pc + (-104) = _
    rw [p1,BitVec.add_assoc];rfl
  have flags : reg s 23 ||| 2 = mask ||| 2 := by rw [h.flags]
  exact ⟨_,.block path (markScope e),⟨f.frame,f.live,pc,f.sp,f.ambient,f.bank⟩,
    h.outside,h.window,h.conn,h.limit,h.work,h.tls,h.base,h.key,h.group,flags,h.cursor,h.bound,h.savedEnd⟩

end Quic.OnClientHello.ARM64
