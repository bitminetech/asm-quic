import Proofs.QuicTPReadRISCV64CopyResult
import Proofs.QuicTPReadPublication

noncomputable section
namespace Quic.TPRead.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.TPRead.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.Vget (relativeAddress)
open Quic.Put24.Contract (Profile)
variable {t : RAMMachine}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}


open EthLib.Networking.Quic (Varint)
variable {q : Pending} {id n : Varint} {key : Nat} {v xs : Wire}


theorem CopyArrived.back (h : CopyArrived a s cur last wire q) (e : Loaded l a)
    (z : CopyGrant a) (seg : Segment a.b (bytes a a.initial) cur last v) (sz : v.length = 16)
    (aligned : tokenMask .linuxRV a.b cur = 0) (fresh : 2 ∉ q.seen) :
    ∃ t, Route engine .linuxRV a.b (readerChildren a)
        [.nested .copy (.inr (.inr (copyTrace a.b cur)))] s t ∧
      (copyTrace a.b cur).length ≤ 121 ∧
      LoopAt l a t 656 cur wire (tokenState q v) ∧ HasWord t 24 last := by
  obtain ⟨t,path,length,pc,regs,snap⟩ := h.execute e z seg sz aligned
  obtain ⟨frame,change,read⟩ := h.snapshot e regs snap seg sz
  have kept : Retained s t := by
    intro j hj
    exact regs _ (by
      intro bad
      rcases bad with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp at hj)
  have apart : TokenFree .linuxRV (saved a.initial) := by
    intro i hi
    simp [saved] at hi
    have : stageOffset .linuxRV = 176 := rfl
    omega
  have back : At (a := a) l t 656 := by
    refine ⟨?_,h.frame.trans frame⟩
    rw [← e.located.entry];exact pc
  exact ⟨t,path,length,⟨back,kept.word (by decide) h.sp,kept.word (by decide) h.conn,
    kept.word (by decide) h.cursor,kept.word (by decide) h.stop,kept.word (by decide) h.seen,
    h.mem.installToken e.geometry fresh apart change read⟩,kept.word (by decide) h.finish⟩

def copyEndLog (b : Buffers) : List Event :=
  [⟨address b.entry 656,fetchWidth (address b.entry 656) 656,[(.read,cell .linuxRV b 168,8)]⟩,
   ⟨address b.entry 658,fetchWidth (address b.entry 658) 658,[]⟩,
   ⟨address b.entry 706,fetchWidth (address b.entry 706) 706,[]⟩]

theorem copyEndScope (e : Loaded l a) : Scoped .linuxRV a.b (copyEndLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 656)
    (by change 656 + _ ≤ 1088;have := (fw 656).2;omega) (fw 656).1 (singleAccess
      (x := (.read,cell .linuxRV a.b 168,8))
      (show reads .linuxRV a.b (cell .linuxRV a.b 168) 8 from
        .inr (.inr (g.frameRead (d := 168) (by decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 658)
    (by change 658 + _ ≤ 1088;have := (fw 658).2;omega) (fw 658).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 706)
    (by change 706 + _ ≤ 1088;have := (fw 706).2;omega) (fw 706).1 noAccess) ?_
  exact .empty

theorem copyEnd (e : Loaded l a) (c : Children RAMMachine)
    (h : LoopAt l a s 656 cur wire q) (finish : HasWord s 24 last) :
    ∃ t, Route engine .linuxRV a.b c ((copyEndLog a.b).map Observation.step) s t ∧
      LoopAt l a t 872 cur wire q ∧ HasWord t 24 last := by
  let ptr := cell .linuxRV a.b 168
  have ok : canRead a.b ptr 8 := ⟨by decide,e.geometry.cellAligned (by decide) (by decide),
    .inr (.inr (e.geometry.frameRead (by decide) (by decide)))⟩
  obtain ⟨r0,p1⟩ := one_load8 e h.pc (src := 2) (dst := 10) (by decide +kernel)
    (tokenMoveDecode10 s (e.controls _ h.pc.frame).2.1) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) _ h.sp 168 rfl ptr rfl ok
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  let u := regStep l.actualEntry 656 s 10 (mappedBytes (mapping a s) ptr 8)
  change At (a := a) l u 658 at p1
  obtain ⟨r1,p2⟩ := one_jal e p1 (dest := 706) (by decide +kernel)
    (tokenMoveDecode11 u (e.controls _ p1.frame).2.1) 48 rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  let w := jumpStep l.actualEntry 658 u (address l.actualEntry 706)
  obtain ⟨r2,p3⟩ := one_jal e p2 (dest := 872) (by decide +kernel)
    (tokenMoveDecode23 w (e.controls _ p2.frame).2.1) 166 rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  let t := jumpStep l.actualEntry 706 w (address l.actualEntry 872)
  have log : [observe (address l.actualEntry 656) 656 s,observe (address l.actualEntry 658) 658 u,
      observe (address l.actualEntry 706) 706 w] = copyEndLog a.b := by
    rw [← e.located.entry]
    simp [observe,copyEndLog,cell,reg2 h.sp]
  have path : Path engine .linuxRV a.b (copyEndLog a.b) s t := by
    rw [← log];exact (r0.path.append r1.path).append r2.path
  exact ⟨t,.block path (copyEndScope e),⟨p3,(h.sp.regKeep (by decide)).jump.jump,
    (h.conn.regKeep (by decide)).jump.jump,(h.cursor.regKeep (by decide)).jump.jump,
    (h.stop.regKeep (by decide)).jump.jump,(h.seen.regKeep (by decide)).jump.jump,h.mem⟩,
    (finish.regKeep (by decide)).jump.jump⟩

end Quic.TPRead.RISCV64
