import Proofs.QuicOnClientHelloX86KeySelect

namespace Quic.OnClientHello.X86_64.Inner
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
open Quic.OnEE (word_read malformed)
variable {q : Offers} {mark cur last : Address} {xs ys : Wire} {hi lo : UInt8} {n : Nat}

def keyTailLog (b : Buffers) : List Event :=
  [⟨b.entry+2103,3,[]⟩,
   ⟨b.entry+2106,5,[]⟩]

theorem keyTailScope (e : Loaded l a) : Scoped os.profile a.b (keyTailLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 2103)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 2106)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem keyTail (e : Loaded l a) (c : Children Cpu) {payload : Wire}
    (h : KeyAt a s 2103 cur last payload xs ys q mark) :
    ∃ t, Route engine os.profile a.b c ((keyTailLog a.b).map Observation.step) s t ∧
      EntriesAt a t (loopPC .shares) (endOf cur payload) last xs ys q mark := by
  have g := h.scan
  have f := g.exit
  have p0 := f.pc
  have r0 := at_inst2103 (s := s) e f.frame f.live p0
  let u := inst2103 s
  have p1 : u.rip = a.b.entry + 2106 := by
    change s.rip + 3 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst2106 (s := u) e f.frame f.live p1
  have path : Path engine os.profile a.b (keyTailLog a.b) s (inst2106 u) := by
    simpa [observe,keyTailLog,p0,p1] using r0.append r1
  have run := Route.block (c := c) path (keyTailScope e)
  have target : u.rip + 5 + (-326) = a.b.entry + 1785 := by
    rw [p1];simp only [BitVec.add_assoc];rfl
  have canon : canonical (a.b.entry+1785) = true :=
    (e.executable _ (e.geometry.site (d := 1785) (by rw [size os];decide))).2
  rw [inst2106,target,Cpu.setRipChecked,if_pos canon] at run
  exact ⟨_,run,⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,g.conn,g.limit,
    g.work,g.tls,g.base,g.key,g.group,g.flags,g.direction,g.params⟩,h.input,h.next,h.limit,h.endPtr⟩

end Quic.OnClientHello.X86_64.Inner
