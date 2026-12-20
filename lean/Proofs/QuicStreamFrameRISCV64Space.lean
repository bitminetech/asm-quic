import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameRISCV64GateImage
import Proofs.QuicStreamFrameRISCV64Measure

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

def roomFullLog (b : Buffers) : List Event :=
  [⟨address b.entry 146,fetchWidth (address b.entry 146) 146,[(.read,b.request+48,8)]⟩,
   ⟨address b.entry 150,fetchWidth (address b.entry 150) 150,[(.read,b.request+56,8)]⟩,
   ⟨address b.entry 154,fetchWidth (address b.entry 154) 154,[]⟩,
   ⟨address b.entry 158,fetchWidth (address b.entry 158) 158,[]⟩]

theorem roomFullScope (e : Loaded l a) : Scoped .linuxRV a.b (roomFullLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 146)
    (by change 146 + _ ≤ 424;have := (fw 146).2;omega) (fw 146).1 (singleAccess
      (x := (.read,a.b.request+48,8)) (show reads .linuxRV a.b (a.b.request+48) 8 from
        .inr (.inr (.inl (inside_offset g.args (d := 48) (by change 48+8 ≤ 64;decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 150)
    (by change 150 + _ ≤ 424;have := (fw 150).2;omega) (fw 150).1 (singleAccess
      (x := (.read,a.b.request+56,8)) (show reads .linuxRV a.b (a.b.request+56) 8 from
        .inr (.inr (.inl (inside_offset g.args (d := 56) (by change 56+8 ≤ 64;decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 154)
    (by change 154 + _ ≤ 424;have := (fw 154).2;omega) (fw 154).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 158)
    (by change 158 + _ ≤ 424;have := (fw 158).2;omega) (fw 158).1 noAccess) ?_
  exact .empty

def roomLog (b : Buffers) (fit : representable b.q) :=
  if b.q.room < overhead b.q fit then (roomFullLog b).take 3 else roomFullLog b

theorem roomScope (e : Loaded l a) (fit : representable a.b.q) : Scoped .linuxRV a.b (roomLog a.b fit) := by
  unfold roomLog
  split
  · exact fun v hv => roomFullScope e v (List.mem_of_mem_take hv)
  · exact roomFullScope e

structure Space (l : Load .linuxRV) (a : Invocation) (fit : representable a.b.q)
    (t : RAMMachine) : Prop where
  active : Active l a t (if a.b.q.room < overhead a.b.q fit then 386 else 162)
  header : HasWord t 22 (headerWord a.b.q fit)
  room : HasWord t 5 (roomWord a.b.q)
  start : HasWord t 6 (startWord a.b.q)
  available : overhead a.b.q fit ≤ a.b.q.room →
    HasWord t 7 (spareWord a.b.q fit)

theorem checkRoom (e : Loaded l a) {fit : representable a.b.q} (h : Active l a s 146)
    (headSize : HasWord s 22 (headerWord a.b.q fit)) :
    ∃ t, Path engine .linuxRV a.b (roomLog a.b fit) s t ∧
      Space l a fit t ∧ bytes a t = bytes a s := by
  have g := e.geometry
  have vals := h.bank.requestWords g e.fields (fun _ valid => mappedWord valid rfl)
  have hit : inside a.b.args (a.b.request+48) 8 := g.requestRead (d := 48) (by decide)
  have last : inside a.b.args (a.b.request+56) 8 := g.requestRead (d := 56) (by decide)
  have req : reg s .x20 = a.b.request := by
    have ptr : s.regs.get? .x20 = some a.b.request := h.request
    simp [reg,ptr]
  have rd : canRead a.b (a.b.request+48) 8 :=
    ⟨by decide,g.requestAligned (d := 48) (by decide) (by decide),.inr (.inr (.inl hit))⟩
  have more : canRead a.b (a.b.request+56) 8 :=
    ⟨by decide,g.requestAligned (d := 56) (by decide) (by decide),.inr (.inr (.inl last))⟩
  have size : mappedBytes (mapping a s) (a.b.request+48) 8 = roomWord a.b.q :=
    (mappedWord (subvalid g.args hit) rfl).trans vals.room
  obtain ⟨r0,p1⟩ := one_load8 e h.pc (src := 20) (dst := 5) (by decide +kernel)
    (inst146 s (e.controls _ h.pc.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ h.request 48 rfl (a.b.request+48) rfl rd (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [size] at r0 p1
  let u := regStep l.actualEntry 146 s 5 (roomWord a.b.q)
  change At (a := a) l u 150 s at p1
  have a1 : Active l a u 150 := h.regNext p1 (by decide)
  have room : HasWord u 5 (roomWord a.b.q) := word_set (validReg _ (by decide)) _
  have start : mappedBytes (mapping a u) (a.b.request+56) 8 = startWord a.b.q :=
    (mappedWord (subvalid g.args last) rfl).trans vals.start
  obtain ⟨r1,p2⟩ := one_load8 e p1 (src := 20) (dst := 6) (by decide +kernel)
    (inst150 u (e.controls _ p1.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ a1.request 56 rfl (a.b.request+56) rfl more (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [start] at r1 p2
  let v := regStep l.actualEntry 150 u 6 (startWord a.b.q)
  change At (a := a) l v 154 s at p2
  have a2 : Active l a v 154 := a1.regNext p2 (by decide)
  have hdr : HasWord v 22 (headerWord a.b.q fit) := by
    apply HasWord.regKeep _ (by decide)
    exact headSize.regKeep (by decide)
  have lhs : HasWord v 5 (roomWord a.b.q) := room.regKeep (by decide)
  have skip : HasWord v 6 (startWord a.b.q) := word_set (validReg _ (by decide)) _
  have first := r0.path
  have second := r1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 146,fetchWidth (address l.actualEntry 146) 146,
    [(.read,reg s .x20+48,8)]⟩] s u at first
  change Path engine .linuxRV a.b [⟨address l.actualEntry 150,fetchWidth (address l.actualEntry 150) 150,
    [(.read,reg u .x20+56,8)]⟩] u v at second
  have req' : reg u .x20 = a.b.request := by
    have ptr : u.regs.get? .x20 = some a.b.request := a1.request
    simp [reg,ptr]
  rw [req] at first
  rw [req'] at second
  have branch := one_bltu e p2 (lhs := 5) (rhs := 22) (target := 386) (by decide +kernel)
    (inst154 v (e.controls _ p2.frame).2.2) 232 _ _ (.inr (validReg _ (by decide)))
    (.inr (validReg _ (by decide))) lhs hdr rfl (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  simp only [roomNat,headerNat] at branch
  by_cases short : a.b.q.room < overhead a.b.q fit
  · simp only [short,decide_true,if_true] at branch
    rw [roomLog,if_pos short,roomFullLog,e.located.entry]
    refine ⟨_,first.append (second.append branch.1.path),⟨?_,?_,?_,?_,fun h => by omega⟩,rfl⟩
    · rw [if_pos short];exact a2.jumpNext branch.2
    · exact jump_keeps hdr (by decide) (by decide)
    · exact jump_keeps lhs (by decide) (by decide)
    · exact jump_keeps skip (by decide) (by decide)
  simp only [short,decide_false,Bool.false_eq_true,if_false] at branch
  let w := skipStep l.actualEntry 154 v
  have p3 : At (a := a) l w 158 s := branch.2
  have a3 : Active l a w 158 := a2.skipNext p3
  obtain ⟨sub,p4⟩ := one_sub e p3 (lhs := 5) (rhs := 22) (dst := 7) (by decide +kernel)
    (inst158 w (e.controls _ p3.frame).2.2) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _
    lhs.skip hdr.skip rfl
  rw [subtraction (Nat.le_of_not_lt short)] at sub p4
  rw [roomLog,if_neg short,roomFullLog,e.located.entry]
  refine ⟨_,first.append (second.append (branch.1.path.append sub.path)),⟨?_,?_,?_,?_,?_⟩,rfl⟩
  · rw [if_neg short];exact a3.regNext p4 (by decide)
  · exact hdr.skip.regKeep (by decide)
  · exact lhs.skip.regKeep (by decide)
  · exact skip.skip.regKeep (by decide)
  · exact fun _ => word_set (validReg _ (by decide)) _

end Quic.StreamFrame.RISCV64
