import Proofs.QuicOnLossTimerX86UnackedSend
import Proofs.QuicOnLossTimerWords

namespace Quic.OnLossTimer.X86_64

open X86
open Quic.Baseline Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

open Quic.SetLossTimer (Space spaceBase unset)
variable {pc : Nat} {i : Address} {best : Option Space} {q : Space}

variable {r : SentRing}

def rewindLog (os : OS) (p : Buffers) (q : Space) : List Event :=
  [⟨p.entry + 464, 5, [(.read, p.pnInput os.profile,8)]⟩,
   ⟨p.entry + 469, 4, [(.read, frameBase p,8)]⟩,
   ⟨p.entry + 473, 7, [(.write, cursor p q,8)]⟩]

theorem rewindScope (e : Loaded load a) (q : Space) :
    Scoped os.profile a.b (rewindLog os a.b q) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 527 := size os a.b
  refine Scoped.cons (g.observed (d := 464) (w := 5) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read, a.b.pnInput os.profile,8) from .inr (.inr g.pnInput.read)))) ?_
  refine Scoped.cons (g.observed (d := 469) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read, frameBase a.b,8) from .inr (.inr (slotCell e).read)))) ?_
  refine Scoped.cons (g.observed (d := 473) (w := 7) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write, cursor a.b q,8) from .inl (g.cursor q)))) ?_
  exact Scoped.empty

theorem rewind (e : Loaded load a) (b : UnackedBack a q r s) (nonapp : q ≠ .application) :
    ∃ t, Runs a (rewindLog os a.b q) s t ∧ Updated a t 480 (rewound a.b (original a) q r) := by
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
  let u118 := op488b442430 s
  have r117 := site117 e p
  have p118 : At a u118 469 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 5 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u119 := op488b0c24 u118
  have r118 := site118 e p118
  have p119 : At a u119 473 := by
    refine ⟨?_,p118.live,p118.frame⟩
    change u118.rip + 4 = _
    rw [p118.pc,BitVec.add_assoc]
    rfl

  have addr : s.regs.rsp + 48 = a.b.pnInput os.profile := by rw [c.sp,pnInputAddr]
  have slot : u118.regs.rsp = frameBase a.b := c.sp
  have ptr : u119.regs.rcx = spaceBase a.b.connection q := by
    change s.mem.readSize .q (s.regs.rsp + 0) = _
    rw [show s.regs.rsp + 0 = frameBase a.b by rw [c.sp];exact BitVec.add_zero _,
      read_word _ _ (slotCell e).fit,h.saved]
  have r119 := site119 e p119
  let t := op48898180010000 u119
  have next : u119.regs.rax = value := by
    change s.mem.readSize .q (s.regs.rsp + 48) = _
    rw [addr,read_word _ _ out.fit];exact b.result
  have store : t.mem = s.mem.writeSize .q (cursor a.b q) value := by
    change s.mem.writeSize .q (u119.regs.rcx + 384) u119.regs.rax = _
    rw [ptr,next];rfl
  have path := r117.append (r118.append r119)
  simp only [observe,p.pc,p118.pc,p119.pc,Ea.addr,Ea.offset,Regs.get,Size.bytes,addr,slot,
    ptr,Bool.false_eq_true,if_false,List.cons_append,List.nil_append,
    show ∀ x : Address, x + 0 = x from fun _ => BitVec.add_zero _] at path

  obtain ⟨fr,eq⟩ := store_at e p.frame (.inl area) store
  rw [←eq] at writtenBank writtenView
  have pc : At a t 480 := by
    refine ⟨?_,p.live,fr⟩
    change u119.rip + 7 = _
    rw [p119.pc,BitVec.add_assoc];rfl
  exact ⟨t,path,⟨pc,c.sp,writtenBank,c.ambient⟩,writtenView,c.state,c.conn⟩

end Quic.OnLossTimer.X86_64
