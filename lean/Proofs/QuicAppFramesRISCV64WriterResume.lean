import Proofs.QuicAppFramesRISCV64WriterBack
noncomputable section
namespace Quic.AppFrames.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.AppFrames.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load .linuxRV}

variable {q : Quic.AppFrames.State} {c : Control}


open Quic.StreamFree.Registered (wordAt)
variable {next : Address} {i d : Nat}

def writerResumeLog (b : Buffers) : List Event :=
  [⟨address b.entry 726,fetchWidth (address b.entry 726) 726,[(.read,cell .linuxRV b 152,8)]⟩,
   ⟨address b.entry 728,fetchWidth (address b.entry 728) 728,[]⟩,
   ⟨address b.entry 730,fetchWidth (address b.entry 730) 730,[]⟩]

theorem writerResume (e : Loaded l a) (h : Active l a s 726 i)
    (bank : Installed .linuxRV a.b (bytes a s) (bytes a s) (dataSlots a))
    (amt : wordAt (bytes a s) (cell .linuxRV a.b 152) = BitVec.ofNat 64 d)
    (link : HasWord s 22 next) :
    ∃ t, Path engine .linuxRV a.b (writerResumeLog a.b) s t ∧
      AtIndex l a t (bytes a s) (i+d) next ∧ Scoped .linuxRV a.b (writerResumeLog a.b) := by
  have g := e.geometry
  have hit : inside (a.b.scratch .linuxRV) (cell .linuxRV a.b 152) 8 :=
    g.frameWord (off := 152) (by decide) (by decide)
  have rd : reads .linuxRV a.b (cell .linuxRV a.b 152) 8 :=
    .inr (.inr (.inr (subinside (Geometry.scratchStack .linuxRV a.b) hit)))
  have plus : a.b.atByte i + BitVec.ofNat 64 d = a.b.atByte (i+d) := atByte_add _ _ _
  have al : (cell .linuxRV a.b 152).toNat % 8 = 0 := by
    rw [show (cell .linuxRV a.b 152).toNat = (a.b.fp .linuxRV).toNat + 152 from
      offset_nat (w := 8) g.frameValid (by change 152+8 ≤ 192;decide) (by decide)]
    have := g.fp_aligned
    omega
  have spAccess : canRead a.b (cell .linuxRV a.b 152) 8 := ⟨by decide,al,rd⟩
  have data : mappedBytes (mapping a s) (cell .linuxRV a.b 152) 8 = BitVec.ofNat 64 d :=
    (mappedWord (subvalid g.scratch hit) rfl).trans amt
  obtain ⟨r0,p1⟩ := one_load8 e h.atSite (src := 2) (dst := 5) (by decide +kernel)
    (inst726 s (e.controls _ h.atSite.frame).2.1) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) _ h.sp 152 rfl (cell .linuxRV a.b 152) rfl spAccess
    (.inl (by simp [duringCall,xreg,volatileReg,ScratchRegister]))
  rw [data] at r0 p1
  let u := regStep l.actualEntry 726 s 5 (BitVec.ofNat 64 d)
  change At (a := a) l u 728 at p1
  have act : Active l a u 728 i := h.regNext p1 (by decide)
  have arg : HasWord u 5 (BitVec.ofNat 64 d) := word_set (validReg _ (by decide)) _
  have path := r0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 726,fetchWidth (address l.actualEntry 726) 726,
    [(.read,reg s .x2+152,8)]⟩] s u at path
  rw [reg2 h.sp] at path
  obtain ⟨r1,p2⟩ := one_add e p1 (lhs := 19) (rhs := 5) (dst := 19) (by decide +kernel)
    (inst728 u (e.controls _ p1.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ act.cursor arg rfl
  rw [plus] at r1 p2
  let v := regStep l.actualEntry 728 u 19 (a.b.atByte (i+d))
  change At (a := a) l v 730 at p2
  have final : Active l a v 730 (i+d) :=
    ⟨p2,act.sp.regKeep (by decide),act.arena.regKeep (by decide),act.packet.regKeep (by decide),
      act.connection.regKeep (by decide),word_set (validReg _ (by decide)) _,act.limit.regKeep (by decide),
      act.report.regKeep (by decide),act.space.regKeep (by decide),act.start.regKeep (by decide)⟩
  have saved : HasWord v 22 next := (link.regKeep (by decide)).regKeep (by decide)
  obtain ⟨ran,back⟩ := one_jal e p2 (dest := 640) (by decide +kernel)
    (inst730 v (e.controls _ p2.frame).2.1) (-90) rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  refine ⟨_,?_,⟨final.jumpNext back,bank,jump_keeps saved (by decide) (by decide)⟩,?_⟩
  · rw [writerResumeLog,e.located.entry]
    exact path.append (r1.path.append ran.path)
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 726) (by change 726 + _ ≤ 774;have := (fw 726).2;omega) (fw 726).1 (singleAccess (x := (.read,cell .linuxRV a.b 152,8)) rd)) ?_
  refine Scoped.cons (g.observed (d := 728) (by change 728 + _ ≤ 774;have := (fw 728).2;omega) (fw 728).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 730) (by change 730 + _ ≤ 774;have := (fw 730).2;omega) (fw 730).1 noAccess) ?_
  exact .empty

end Quic.AppFrames.RISCV64
