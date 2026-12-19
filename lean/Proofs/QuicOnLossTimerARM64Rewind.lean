import Proofs.QuicOnLossTimerARM64UnackedSend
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

variable {r : SentRing}

def rewindLog (os : OS) (p : Buffers) (q : Space) : List Event :=
  [⟨p.entry + 460, 4, [(.read, p.pnInput os.profile,8)]⟩,
   ⟨p.entry + 464, 4, [(.write, cursor p q,8)]⟩]

theorem rewindScope (e : Loaded load a) (q : Space) :
    Scoped os.profile a.b (rewindLog os a.b q) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 516 := size os a.b
  refine Scoped.cons (g.observed (d := 460) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read, a.b.pnInput os.profile,8) from .inr (.inr g.pnInput.read)))) ?_
  refine Scoped.cons (g.observed (d := 464) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write, cursor a.b q,8) from .inl (g.cursor q)))) ?_
  exact Scoped.empty

theorem rewind (e : Loaded load a) (b : UnackedBack a q r s) (nonapp : q ≠ .application) :
    ∃ t, Runs a (rewindLog os a.b q) s t ∧ Updated a t 468 (rewound a.b (original a) q r) := by
  have h := b.pending
  have c := h.current
  have g := e.geometry
  have out := g.pnInput
  have area := g.cursor q
  have bank : Saved a (bytes s.mem) := c.bank
  let value := (probeFields a.b (original a) q r).sent.toBitVec
  have writtenBank := bank.stateStore e area value
  have writtenView := c.view.written_both (cursor a.b q) value
  rw [rewound,if_neg nonapp]
  have p := c.here

  have addr : s.sp + 112 = a.b.pnInput os.profile := by rw [c.sp,pnInputAddr]
  let u116 := opf9403be9 s
  have r115 := site115 e p (aligned_sp e c.sp) (by rw [addr];exact p.frame.read e _ _ (.inr (.inr out.read)))
  have p116 : At a u116 464 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl

  have ptr : reg u116 23 = spaceBase a.b.connection q := h.saved
  have r116 := site116 e p116 (by rw [ptr];exact p.frame.write e _ _ (.inl area))
  let t := opf900c2e9 u116
  have next : reg u116 9 = value := by
    change s.mem.read64 (s.sp + 112) = _
    rw [addr,read_word _ _ out.fit];exact b.result
  have store : t.mem = s.mem.write64 (cursor a.b q) value := by
    change s.mem.write64 (reg u116 23 + 384) (reg u116 9) = _
    rw [ptr,next];rfl
  have path := r115.append r116
  simp only [observe,ptr,addr,List.cons_append,List.nil_append] at path

  obtain ⟨fr,eq⟩ := store_at e p.frame (.inl area) store
  rw [←eq] at writtenBank writtenView
  have pc : At a t 468 := by
    refine ⟨?_,p.live,fr⟩
    change u116.pc + 4 = _
    rw [p116.pc,BitVec.add_assoc];rfl
  exact ⟨t,path,⟨pc,c.sp,writtenBank,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28⟩,writtenView,c.state,c.conn⟩

end Quic.OnLossTimer.ARM64
