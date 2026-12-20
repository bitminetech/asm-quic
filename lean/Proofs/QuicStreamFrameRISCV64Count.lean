import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameRISCV64GateImage
import Proofs.QuicStreamFrameRISCV64CountSites

noncomputable section
namespace Quic.StreamFrame.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamFrame.Registered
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

def countLog (b : Buffers) : List Event :=
  [⟨address b.entry 162,fetchWidth (address b.entry 162) 162,[(.read,b.request+8,8)]⟩,
   ⟨address b.entry 166,fetchWidth (address b.entry 166) 166,[(.read,b.request+16,8)]⟩,
   ⟨address b.entry 170,fetchWidth (address b.entry 170) 170,[]⟩]

theorem countScope (e : Loaded l a) : Scoped .linuxRV a.b (countLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 162)
    (by change 162 + _ ≤ 424;have := (fw 162).2;omega) (fw 162).1 (singleAccess
      (x := (.read,a.b.request+8,8)) (show reads .linuxRV a.b (a.b.request+8) 8 from
        .inr (.inr (.inl (inside_offset g.args (d := 8) (by change 8+8 ≤ 64;decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 166)
    (by change 166 + _ ≤ 424;have := (fw 166).2;omega) (fw 166).1 (singleAccess
      (x := (.read,a.b.request+16,8)) (show reads .linuxRV a.b (a.b.request+16) 8 from
        .inr (.inr (.inl (inside_offset g.args (d := 16) (by change 16+8 ≤ 64;decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 170)
    (by change 170 + _ ≤ 424;have := (fw 170).2;omega) (fw 170).1 noAccess) ?_
  exact .empty

structure Offer (l : Load .linuxRV) (a : Invocation) (fit : representable a.b.q)
    (t : RAMMachine) (pc n : Nat) (fin : Bool) : Prop where
  active : Active l a t pc
  header : HasWord t 22 (headerWord a.b.q fit)
  room : HasWord t 5 (roomWord a.b.q)
  start : HasWord t 6 (startWord a.b.q)
  count : HasWord t 24 (BitVec.ofNat 64 n)
  flag : HasWord t 28 (finWord fin)

theorem compareCount (e : Loaded l a) {fit : representable a.b.q} (space : Space l a fit s)
    (ok : overhead a.b.q fit ≤ a.b.q.room) :
    ∃ t, Path engine .linuxRV a.b (countLog a.b) s t ∧
      Offer l a fit t (if a.b.q.count ≤ spare a.b.q fit then 182 else 174) a.b.q.count a.b.q.fin ∧
      HasWord t 7 (spareWord a.b.q fit) ∧
      bytes a t = bytes a s := by
  have g := e.geometry
  have h := space.active
  rw [if_neg (Nat.not_lt.mpr ok)] at h
  have available := space.available ok
  have vals := h.bank.requestWords g e.fields (fun _ valid => mappedWord valid rfl)
  have hit8 : inside a.b.args (a.b.request+8) 8 := g.requestRead (d := 8) (by decide)
  have hit16 : inside a.b.args (a.b.request+16) 8 := g.requestRead (d := 16) (by decide)
  have bound : (countWord a.b.q).toNat = a.b.q.count := by
    rw [countWord,BitVec.toNat_ofNat,Nat.mod_eq_of_lt vals.bounded]
  have req : reg s .x20 = a.b.request := by
    have ptr : s.regs.get? .x20 = some a.b.request := h.request
    simp [reg,ptr]
  have rd : canRead a.b (a.b.request+8) 8 :=
    ⟨by decide,g.requestAligned (d := 8) (by decide) (by decide),.inr (.inr (.inl hit8))⟩
  have more : canRead a.b (a.b.request+16) 8 :=
    ⟨by decide,g.requestAligned (d := 16) (by decide) (by decide),.inr (.inr (.inl hit16))⟩
  have size : mappedBytes (mapping a s) (a.b.request+8) 8 = finWord a.b.q.fin :=
    (mappedWord (subvalid g.args hit8) rfl).trans vals.fin
  obtain ⟨r0,p1⟩ := one_load8 e h.pc (src := 20) (dst := 28) (by decide +kernel)
    (inst162 s (e.controls _ h.pc.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ h.request 8 rfl (a.b.request+8) rfl rd (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [size] at r0 p1
  let u := regStep l.actualEntry 162 s 28 (finWord a.b.q.fin)
  change At (a := a) l u 166 s at p1
  have a1 : Active l a u 166 := h.regNext p1 (by decide)
  have room : HasWord u 28 (finWord a.b.q.fin) := word_set (validReg _ (by decide)) _
  have start : mappedBytes (mapping a u) (a.b.request+16) 8 = countWord a.b.q :=
    (mappedWord (subvalid g.args hit16) rfl).trans vals.count
  obtain ⟨r1,p2⟩ := one_load8 e p1 (src := 20) (dst := 24) (by decide +kernel)
    (inst166 u (e.controls _ p1.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ a1.request 16 rfl (a.b.request+16) rfl more (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [start] at r1 p2
  let v := regStep l.actualEntry 166 u 24 (countWord a.b.q)
  change At (a := a) l v 170 s at p2
  have a2 : Active l a v 170 := a1.savedNext p2 (.inr rfl)
  have hdr : HasWord v 22 (headerWord a.b.q fit) := by
    apply HasWord.regKeep _ (by decide)
    exact space.header.regKeep (by decide)
  have lhs : HasWord v 28 (finWord a.b.q.fin) := room.regKeep (by decide)
  have skip : HasWord v 24 (countWord a.b.q) := word_set (validReg _ (by decide)) _
  have first := r0.path
  have second := r1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 162,fetchWidth (address l.actualEntry 162) 162,
    [(.read,reg s .x20+8,8)]⟩] s u at first
  change Path engine .linuxRV a.b [⟨address l.actualEntry 166,fetchWidth (address l.actualEntry 166) 166,
    [(.read,reg u .x20+16,8)]⟩] u v at second
  have req' : reg u .x20 = a.b.request := by
    have ptr : u.regs.get? .x20 = some a.b.request := a1.request
    simp [reg,ptr]
  rw [req] at first
  rw [req'] at second
  have cap : HasWord v 5 (roomWord a.b.q) := by
    apply HasWord.regKeep _ (by decide)
    exact space.room.regKeep (by decide)
  have beginAt : HasWord v 6 (startWord a.b.q) := by
    apply HasWord.regKeep _ (by decide)
    exact space.start.regKeep (by decide)
  have remaining : HasWord v 7 (spareWord a.b.q fit) := by
    apply HasWord.regKeep _ (by decide)
    exact available.regKeep (by decide)
  have branch := one_branch e p2 (lhs := 7) (rhs := 24) (target := 182) (by decide +kernel)
    (inst170 v (e.controls _ p2.frame).2.2) .ge 12 _ _ (.inr (validReg _ (by decide)))
    (.inr (validReg _ (by decide))) remaining skip rfl (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have test : Quic.HeapFree.RISCV64.Condition.ge.holds (spareWord a.b.q fit) (countWord a.b.q) =
      decide (a.b.q.count ≤ spare a.b.q fit) := by
    simp [Quic.HeapFree.RISCV64.Condition.holds,bound,spareNat]
  simp only [test] at branch
  rw [countLog,e.located.entry]
  by_cases enough : a.b.q.count ≤ spare a.b.q fit
  · simp only [enough,decide_true,if_true] at branch ⊢
    refine ⟨_,first.append (second.append branch.1.path),⟨a2.jumpNext branch.2,?_,?_,?_,?_,?_⟩,?_,rfl⟩
    · exact jump_keeps hdr (by decide) (by decide)
    · exact jump_keeps cap (by decide) (by decide)
    · exact jump_keeps beginAt (by decide) (by decide)
    · exact jump_keeps skip (by decide) (by decide)
    · exact jump_keeps lhs (by decide) (by decide)
    · exact jump_keeps remaining (by decide) (by decide)
  · simp only [enough,decide_false,Bool.false_eq_true,if_false] at branch ⊢
    exact ⟨_,first.append (second.append branch.1.path),
      ⟨a2.skipNext branch.2,hdr.skip,cap.skip,beginAt.skip,skip.skip,lhs.skip⟩,remaining.skip,rfl⟩

end Quic.StreamFrame.RISCV64
