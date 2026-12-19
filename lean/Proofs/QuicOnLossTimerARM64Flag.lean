import Proofs.QuicOnLossTimerARM64Focus
import Proofs.QuicOnLossTimerWords

namespace Quic.OnLossTimer.ARM64

open Arm64
open Quic.Baseline Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

open Quic.SetLossTimer (Space spaceBase unset)
variable {pc : Nat} {i : Address} {best : Option Space} {q : Space}

def setFlagLog (p : Buffers) (q : Space) : List Event :=
  [⟨p.entry + 416, 4, [(.read, spaceBase p.connection q,8)]⟩,
   ⟨p.entry + 420, 4, []⟩,
   ⟨p.entry + 424, 4, [(.write, spaceBase p.connection q,8)]⟩]

theorem setFlagScope (e : Loaded load a) (q : Space) :
    Scoped os.profile a.b (setFlagLog a.b q) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 516 := size os a.b
  refine Scoped.cons (g.observed (d := 416) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read, spaceBase a.b.connection q,8) from .inr (.inl (g.flag q))))) ?_
  refine Scoped.cons (g.observed (d := 420) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 424) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write, spaceBase a.b.connection q,8) from .inl (g.flag q)))) ?_
  exact Scoped.empty

theorem setFlag (e : Loaded load a) (h : Pending a q 416 (original a) s) :
    ∃ t, Runs a (setFlagLog a.b q) s t ∧ Pending a q 428 (posted a.b (original a) q) t := by
  have c := h.current
  have g := e.geometry
  have area := g.flag q
  have w := c.view.flag g q
  have bank : Saved a (bytes s.mem) := c.bank
  let value := flagWord a.b (original a) q ||| 8
  have writtenBank := bank.stateStore e area value
  have writtenView := c.view.written_both (spaceBase a.b.connection q) value
  have p := c.here
  let u105 := opf94002e9 s
  have r104 := site104 e p (by rw [h.saved];exact p.frame.read e _ _ (.inr (.inl area)))
  have p105 : At a u105 420 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u106 := opb27d0129 u105
  have r105 := site105 e p105
  have p106 : At a u106 424 := by
    refine ⟨?_,p105.live,p105.frame⟩
    change u105.pc + 4 = _
    rw [p105.pc,BitVec.add_assoc]
    rfl

  have ptr : reg u106 23 = spaceBase a.b.connection q := h.saved
  have r106 := site106 e p106 (by rw [ptr];exact p.frame.write e _ _ (.inl area))
  let t := opf90002e9 u106
  have next : reg u106 9 = value := by
    change (s.mem.read64 (reg s 23) ||| 8#64) = _
    rw [h.saved,read_word _ _ w.fit,w.value];rfl
  have store : t.mem = s.mem.write64 (spaceBase a.b.connection q) value := by
    change s.mem.write64 (reg u106 23) (reg u106 9) = _
    rw [ptr,next]
  have path := r104.append (r105.append r106)
  simp only [observe,ptr,h.saved,List.cons_append,List.nil_append] at path

  obtain ⟨fr,eq⟩ := store_at e p.frame (.inl area) store
  rw [←eq] at writtenBank writtenView
  have pc : At a t 428 := by
    refine ⟨?_,p.live,fr⟩
    change u106.pc + 4 = _
    rw [p106.pc,BitVec.add_assoc];rfl
  refine ⟨t,path,⟨⟨pc,c.sp,writtenBank,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28⟩,writtenView,c.state,c.conn⟩,h.index,?_⟩
  exact ptr

end Quic.OnLossTimer.ARM64
