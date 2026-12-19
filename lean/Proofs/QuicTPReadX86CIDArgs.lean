import Proofs.QuicTPReadX86CIDArgSites
import Proofs.QuicTPReadCIDSpill

namespace Quic.TPRead.X86_64
open X86
open Quic.Baseline Quic.TPRead.Registered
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

open Quic.Vget (relativeAddress)
open Quic.TPWrite.X86_64 (byteRead)
variable {t : Cpu}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}


open EthLib.Networking.Quic (Varint)
variable {q : Pending} {id n : Varint} {key : Nat} {v xs : Wire}

variable {k : Identity}

structure CIDArgs (a : Invocation os) (s : Cpu) (k : Identity)
    (cur last : Address) (wire v : Wire) (q : Pending) : Prop where
  loop : LoopAt a s (cidOffset k) cur wire q
  ptr : s.regs.rdi = (a.b.slot os.profile)
  sizePtr : s.regs.rsi = (cell os.profile a.b (countOffset os.profile))
  record : s.regs.rdx = (Quic.Equal.address a.b.connection k.offset)
  output : s.regs.rcx = (cell os.profile a.b (resultOffset os.profile))
  finish : wordAt (bytes s.mem) (cell os.profile a.b 24) = last
  count : wordAt (bytes s.mem) (cell os.profile a.b (countOffset os.profile)) = BitVec.ofNat 64 v.length
  data : Stores s.mem.read (a.b.slot os.profile) v

def cidArgsLog (k : Identity) (b : Buffers) : List Event :=
  [⟨b.entry + BitVec.ofNat 64 (passSite k + 0),2,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (passSite k + 2),5,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (passSite k + 7),7,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (passSite k + 14),5,[]⟩]

theorem cidArgsScope (k : Identity) (e : Loaded l a) : Scoped os.profile a.b (cidArgsLog k a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := passSite k + 0)
    (by rw [size os];cases k <;> decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := passSite k + 2)
    (by rw [size os];cases k <;> decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := passSite k + 7)
    (by rw [size os];cases k <;> decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := passSite k + 14)
    (by rw [size os];cases k <;> decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem passCID (e : Loaded l a) (c : Children Cpu)
    (input : CIDInput a s k cur last wire v q) (small : v.length ≤ 20) :
    ∃ t, Route engine os.profile a.b c ((cidArgsLog k a.b).map Observation.step) s t ∧
      CIDArgs a t k cur last wire v q := by
  have h := input.atPass
  have g := e.geometry
  have p0 := h.pc
  have r0 := argOpStep0 k (s := s) e h.frame h.live p0
  let u := argOp0 s
  have p1 : u.rip = a.b.entry + BitVec.ofNat 64 (passSite k + 2) := by
    change s.rip + 2 = _
    rw [p0];simp only [BitVec.ofNat_add,BitVec.add_assoc];rfl
  have r1 := argOpStep1 k (s := u) e (h.frame.sameMem rfl) h.live p1
  let w := argOp1 u
  have p2 : w.rip = a.b.entry + BitVec.ofNat 64 (passSite k + 7) := by
    change u.rip + 5 = _
    rw [p1];simp only [BitVec.ofNat_add,BitVec.add_assoc];rfl
  have r2 := argOpStep2 k (s := w) e (h.frame.sameMem rfl) h.live p2
  let y := argOp2 k w
  have p3 : y.rip = a.b.entry + BitVec.ofNat 64 (passSite k + 14) := by
    change w.rip + 7 = _
    rw [p2];simp only [BitVec.ofNat_add,BitVec.add_assoc];rfl
  have r3 := argOpStep3 k (s := y) e (h.frame.sameMem rfl) h.live p3
  let z := argOp3 y
  have p4 : z.rip = a.b.entry + BitVec.ofNat 64 (passSite k + 19) := by
    change y.rip + 5 = _
    rw [p3];simp only [BitVec.ofNat_add,BitVec.add_assoc];rfl
  have path : Path engine os.profile a.b (cidArgsLog k a.b) s z := by
    have steps := ((r0.append r1).append r2).append r3
    simpa [observe,cidArgsLog,p0,p1,p2,p3] using steps
  rw [afterPass] at p4
  refine ⟨z,.block path (cidArgsScope k e),⟨h.frame.sameMem rfl,h.live,p4,h.sp,h.conn,h.cursor,h.stop,
    h.stage,h.df,h.ambient,h.mem⟩,input.slot,?_,?_,?_,input.finish,?_,input.data⟩
  · change s.regs.rsp + 16 = _
    rw [h.sp];cases os <;> rfl
  · change s.regs.rbx + BitVec.ofNat 64 k.offset = _
    rw [h.conn];rfl
  · change s.regs.rsp + 80 = _
    rw [h.sp];cases os <;> rfl
  · rw [show countOffset os.profile = 16 by cases os <;> rfl]
    exact input.count

end Quic.TPRead.X86_64
