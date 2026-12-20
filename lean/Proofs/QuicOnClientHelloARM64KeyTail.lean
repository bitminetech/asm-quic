import Proofs.QuicOnClientHelloARM64KeySelect

namespace Quic.OnClientHello.ARM64.Inner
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
open Quic.OnEE (word_read malformed)
variable {q : Offers} {mark cur last : Address} {xs ys : Wire} {hi lo : UInt8} {n : Nat}

def keyTailLog (b : Buffers) : List Event :=
  [⟨b.entry+1652,4,[]⟩,
   ⟨b.entry+1656,4,[]⟩]

theorem keyTailScope (e : Loaded l a) : Scoped os.profile a.b (keyTailLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1652)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1656)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem keyTail (e : Loaded l a) (c : Children Arm64.State) {payload : Wire}
    (h : KeyAt a s 1652 cur last payload xs ys q mark) :
    ∃ t, Route engine os.profile a.b c ((keyTailLog a.b).map Observation.step) s t ∧
      EntriesAt a t (loopPC .shares) (endOf cur payload) last xs ys q mark := by
  have g := h.scan
  have f := g.exit
  have p0 := f.pc
  have r0 := at_inst1652 (s := s) e f.frame f.live p0
  let u := inst1652 s
  have p1 : u.pc = a.b.entry + 1656 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst1656 (s := u) e f.frame f.live p1
  have path : Path engine os.profile a.b (keyTailLog a.b) s (inst1656 u) := by
    exact r0.append r1
  have run := Route.block (c := c) path (keyTailScope e)
  have target : u.pc + (-264) = a.b.entry + 1392 := by
    rw [p1];simp only [BitVec.add_assoc];rfl
  rw [inst1656,target] at run
  exact ⟨_,run,⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,g.conn,g.limit,
    g.work,g.tls,g.base,g.key,g.group,g.flags,g.params⟩,h.input,h.next,h.limit,h.endPtr⟩

end Quic.OnClientHello.ARM64.Inner
