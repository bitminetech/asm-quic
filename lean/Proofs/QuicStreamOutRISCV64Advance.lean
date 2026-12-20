import Proofs.QuicStreamOutResponse
import Proofs.QuicStreamOutStage
import Proofs.QuicStreamOutRISCV64Prefix
import Proofs.QuicStreamOutRISCV64TestAdvance

noncomputable section
namespace Quic.StreamOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamOut.Registered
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

variable {q : Quic.StreamOut.State} {c : Control}


open Quic.StreamFree.Registered (wordAt)
variable {m : Bytes} {job : Transfer} {sel : Selector}


open Quic.HeapFree.RISCV64 (Condition)
variable {tag : Address} {ans : StreamFrame.Result}

def advanceCursorLog (b : Buffers) : List Event :=
  [⟨address b.entry 934,fetchWidth (address b.entry 934) 934,[]⟩,
   ⟨address b.entry 936,fetchWidth (address b.entry 936) 936,[(.read,localPtr .linuxRV b 64,8)]⟩]

theorem advanceCursorScope (e : Loaded l a) : Scoped .linuxRV a.b (advanceCursorLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 934)
    (by change 934 + _ ≤ 1040;have := (fw 934).2;omega) (fw 934).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 936)
    (by change 936 + _ ≤ 1040;have := (fw 936).2;omega) (fw 936).1 (singleAccess
      (x := (.read,localPtr .linuxRV a.b 64,8)) (g.reportRead (d := 64) (by decide)))) ?_
  exact .empty


theorem advanceCursor (e : Loaded l a) (h : Active l a s 934 q.wire.length)
    (amount : HasWord s 11 (BitVec.ofNat 64 ans.report.2))
    (count : wordAt (bytes a s) (localPtr .linuxRV a.b 64) = BitVec.ofNat 64 ans.report.1)
    (selWord : HasWord s 22 sel.word) :
    ∃ t, Path engine .linuxRV a.b (advanceCursorLog a.b) s t ∧
      Active l a t 938 (afterFrame a.b q job ans).wire.length ∧
      bytes a t = bytes a s ∧ HasWord t 22 sel.word ∧ HasWord t 10 (BitVec.ofNat 64 ans.report.1) := by
  have g := e.geometry
  obtain ⟨step,p1⟩ := one_add e h.atSite (lhs := 19) (rhs := 11) (dst := 19) (by decide +kernel)
    (inst934 s (e.controls _ h.atSite.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ h.cursor amount rfl
  rw [frameCursor (job := job)] at step p1
  let u := regStep l.actualEntry 934 s 19 (a.b.atByte (afterFrame a.b q job ans).wire.length)
  change At (a := a) l u 936 at p1
  have h1 : Active l a u 936 (afterFrame a.b q job ans).wire.length :=
    ⟨p1,h.sp.regKeep (by decide),
     h.arena.regKeep (by decide),
     h.packet.regKeep (by decide),
     h.stream.regKeep (by decide),
     h.connection.regKeep (by decide),
     word_set (validReg _ (by decide)) _,
     h.limit.regKeep (by decide),
     h.slot.regKeep (by decide),
     h.report.regKeep (by decide),
     h.space.regKeep (by decide),
     h.start.regKeep (by decide)⟩
  have code : HasWord u 22 sel.word := selWord.regKeep (by decide)
  have rd : canRead a.b (localPtr .linuxRV a.b 64) 8 :=
    ⟨by decide,g.localAlign (by decide) (by decide),g.reportRead (by decide)⟩
  have amt : mappedBytes (mapping a u) (localPtr .linuxRV a.b 64) 8 =
      BitVec.ofNat 64 ans.report.1 :=
    (mappedWord (g.reportValid (d := 64) (by decide)) rfl).trans count
  obtain ⟨mv,p2⟩ := one_load8 e p1 (src := 2) (dst := 10) (by decide +kernel)
    (inst936 u (e.controls _ p1.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ h1.sp 176 rfl (localPtr .linuxRV a.b 64) rfl rd
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [amt] at mv p2
  have tailPath := mv.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 936,fetchWidth (address l.actualEntry 936) 936,
    [(.read,reg u .x2+176,8)]⟩] u _ at tailPath
  rw [reg2 h1.sp] at tailPath
  rw [advanceCursorLog,e.located.entry]
  exact ⟨_,step.path.append tailPath,h1.regNext p2 (by decide),rfl,
    code.regKeep (by decide),word_set (validReg _ (by decide)) _⟩

end Quic.StreamOut.RISCV64
