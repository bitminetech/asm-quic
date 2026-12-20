import Proofs.QuicOnClientHelloARM64CertifyReader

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
variable {r : ReaderPlan os.profile} {lo : Address} {xs : Wire}

def launchLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+1944,4,[(.read,cell p b 40,16)]⟩,
   ⟨b.entry+1948,4,[]⟩]

theorem launchScope (e : Loaded l a) : Scoped os.profile a.b (launchLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.restoreRead (off := 1944) (d := 40) (by rw [size os];decide) (by decide)
    (by cases os <;> decide) (by decide)) ?_
  refine Scoped.cons (g.observed (d := 1948)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

structure Carried (a : Invocation os) (s : Arm64.State) (choice : Selection) : Prop where
  tls : reg s 20 = a.b.tls
  key : reg s 24 = keyWord a.b choice
  group : reg s 26 = groupWord choice
  length : reg s 25 = lengthWord choice

theorem launch {choice : Selection} (e : Loaded l a) (z : ReaderImage a r)
    (h : Selected a s lo xs choice) :
    ∃ t, Route engine os.profile a.b (children a r)
      ((launchLog os.profile a.b).map Observation.step) s t ∧ Calling a r t lo xs ∧ Carried a t choice := by
  have f := h.exit
  have target := readerTarget e.located e.link e.incoming.1
  obtain ⟨arg,limit⟩ := h.params
  obtain ⟨tail,span⟩ := h.data
  have g := e.geometry
  have al : s.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [f.sp];exact g.fp_aligned
  have a0 : s.sp+40 = cell os.profile a.b 40 := by rw [f.sp];rfl
  have a1 : s.sp+40+8 = cell os.profile a.b 48 := by rw [f.sp,BitVec.add_assoc];rfl
  let u := inst1944 s
  have r0 := at_inst1944 e f.frame f.live f.pc al
    (Framed.read e f.frame _ _ (by rw [a0];exact .inr (.inr (.inl (g.frameRead (d := 40) (by cases os <;> decide) (by decide))))))
    (Framed.read e f.frame _ _ (by rw [a1];exact .inr (.inr (.inl (g.frameRead (d := 48) (by cases os <;> decide) (by decide))))))
  have p1 : u.pc = a.b.entry+1948 := by
    change s.pc+4 = _
    rw [f.pc,BitVec.add_assoc];rfl
  let t := inst1948 u
  have r1 := at_inst1948 (s := u) e f.frame f.live p1
  have path : Path engine os.profile a.b (launchLog os.profile a.b) s t := by
    have obs : observe a.b.entry 486 s = ⟨a.b.entry+1944,4,[(.read,cell os.profile a.b 40,16)]⟩ := by
      rw [← a0];rfl
    rw [obs] at r0
    exact r0.append r1
  have pc : t.pc = a.b.child .params := by
    change u.pc + (-9612) = _
    rw [target,p1,BitVec.add_assoc];cases os <;> rfl
  have ret : reg t 30 = a.b.entry+1952 := by
    change u.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have lo' : reg t 0 = lo := by
    change s.mem.read64 (s.sp+40) = _
    rw [a0,read_word _ _ (g.frameFit (d := 40) (by cases os <;> decide))]
    exact arg
  have hi' : reg t 1 = endOf lo xs := by
    change s.mem.read64 (s.sp+40+8) = _
    rw [a1,read_word _ _ (g.frameFit (d := 48) (by cases os <;> decide))]
    exact limit
  exact ⟨t,.block path (launchScope e),⟨f.frame,h.outside,f.bank,f.ambient,
    by unfold liveReader;rw [lo',hi'],
    certifyReader (s := t) e z f.frame h.outside span pc f.sp ret lo' hi' h.conn f.live,
    span.readerWire r⟩,h.tls,h.key,h.group,h.length⟩

end Quic.OnClientHello.ARM64
