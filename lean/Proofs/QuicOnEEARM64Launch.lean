import Proofs.QuicOnEEARM64CertifyReader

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
variable {r : ReaderPlan os.profile} {lo : Address} {xs : Wire}

def launchLog (b : Buffers) : List Event :=
  [⟨b.entry+468,4,[]⟩,
   ⟨b.entry+472,4,[]⟩,
   ⟨b.entry+476,4,[]⟩]

theorem launchScope (e : Loaded l a) : Scoped os.profile a.b (launchLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 468)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 472)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 476)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem launch (e : Loaded l a) (z : ReaderImage a r)
    (h : ScanAt a s 468 ⟨true,some xs⟩ lo) :
    ∃ t, Route engine os.profile a.b (children a r)
      ((launchLog a.b).map Observation.step) s t ∧ Calling a r t lo xs := by
  have f := h.exit
  have target := readerTarget e.located e.link e.incoming.1
  obtain ⟨arg,limit⟩ := h.params xs rfl
  obtain ⟨tail,span⟩ := h.deferred xs rfl
  have p0 : s.pc = a.b.entry + 468 := f.pc
  let u := inst468 s
  have r0 := at_inst468 (s := s) e f.frame f.live p0
  have p1 : u.pc = a.b.entry+472 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  let w := inst472 u
  have r1 := at_inst472 (s := u) e f.frame f.live p1
  have p2 : w.pc = a.b.entry+476 := by
    change u.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  let t := inst476 w
  have r2 := at_inst476 (s := w) e f.frame f.live p2
  have path : Path engine os.profile a.b (launchLog a.b) s t := r0.append (r1.append r2)
  have pc : t.pc = a.b.child .params := by
    change w.pc + (-4780) = _
    rw [target,p2,BitVec.add_assoc];cases os <;> rfl
  have ret : reg t 30 = a.b.entry+480 := by
    change w.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  have lo' : reg t 0 = lo := arg
  have hi' : reg t 1 = endOf lo xs := limit
  exact ⟨t,.block path (launchScope e),f.frame,h.outside,f.bank,f.ambient,
    by unfold liveReader;rw [lo',hi'],
    certifyReader (s := t) e z f.frame h.outside span pc f.sp ret lo' hi' h.conn f.live,
    span.readerWire r⟩

end Quic.OnEE.ARM64
