import Proofs.QuicOnAckRISCV64RecordFlag

noncomputable section
namespace Quic.OnAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnAck.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 22000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM


open Quic.StreamFree.Registered (wordAt)
variable {q : Request} {k : SpaceID} {m : Bytes}

variable {u : Bytes} {z : Evidence} {v n : Address} {row : Receipt} {rs : List Range}

theorem one_srli {origin : RAMMachine} {a : Invocation} {load : Load .linuxRV} (entry : Loaded load a)
    {s : RAMMachine} {off src dst : Nat} (h : At (origin := origin) (a := a) load s off) (site : off ∈ rvSites)
    {op : instruction} (dec : (decodeAt off).run s = .ok op s)
    (known : ReadableReg src) (writes : WritesReg dst) (allow : duringCall (xreg dst)) (v : Address) (has : HasWord s src v)
    (imm : BitVec 6)
    (encoding : Quic.HeapFree.RISCV64.expand (expand op) = .SHIFTIOP (imm, r (BitVec.ofNat 5 src), r (BitVec.ofNat 5 dst), .SRLI)) :
    Runs a [observe (address load.actualEntry off) off s] s
        (regStep load.actualEntry off s dst (v >>> imm.toNat)) ∧
      At (origin := origin) (a := a) load (regStep load.actualEntry off s dst (v >>> imm.toNat)) (off + instructionWidth off) := by
  apply one_reg entry h site dec writes _ (Or.inl allow)
  unfold executeLeaf
  rw [encoding]
  have r1 := stage_reads load.actualEntry off src _ known has
  simp only [execute_SHIFTIOP,run_bind,r1,run_pure]
  have count : Sail.BitVec.extractLsb imm ((↑Functions.log2_xlen : Int) - 1).toNat 0 = imm :=
    BitVec.extractLsb'_eq_self
  rw [count]
  erw [xregWrite _ dst writes]
  rfl


def recordSpace (row : Receipt) := (row.info >>> 16) &&& 255

structure Candidate (l : Load .linuxRV) (a : Invocation) (q : Request) (k : SpaceID) (m u : Bytes)
    (z : Evidence) (v n : Address) (row : Receipt) (s : RAMMachine) (pc : Nat) : Prop where
  cursor : Indexed l a q k m u z n s pc
  ptr : HasWord s 10 v
  info : HasWord s 5 row.info

abbrev Pending (l : Load .linuxRV) (a : Invocation) (q : Request) (k : SpaceID) (m u : Bytes)
    (z : Evidence) (v n : Address) (row : Receipt) (s : RAMMachine) (pc : Nat) : Prop :=
  Candidate l a q k m u z v n row s pc ∧ HasWord s 6 row.number

def packetKeyLog (b : Buffers) : List Event :=
  [⟨address b.entry 322,fetchWidth (address b.entry 322) 322,[]⟩,
   ⟨address b.entry 326,fetchWidth (address b.entry 326) 326,[]⟩,
   ⟨address b.entry 330,fetchWidth (address b.entry 330) 330,[]⟩]

theorem packetKeyScope (e : Loaded l a) : Scoped .linuxRV a.b (packetKeyLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 322)
    (by change 322 + _ ≤ 752;have := (fw 322).2;omega) (fw 322).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 326)
    (by change 326 + _ ≤ 752;have := (fw 326).2;omega) (fw 326).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 330)
    (by change 330 + _ ≤ 752;have := (fw 330).2;omega) (fw 330).1 noAccess) ?_
  exact .empty

theorem packetKey (e : Loaded l a) (h : Candidate l a q k m u z v n row s 322) :
    ∃ t, Path engine .linuxRV a.b (packetKeyLog a.b) s t ∧
      Candidate l a q k m u z v n row t (if recordSpace row ≠ q.space then 274 else 334) := by
  have act := h.cursor.sweep.active
  let u0 := s
  have p0 := act.atSite
  obtain ⟨mv0,p1⟩ := one_srli e (off := 322) p0 (src := 5) (dst := 6) (by decide +kernel)
    (inst322 u0 (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h.info 16 rfl
  let u1 := regStep l.actualEntry 322 u0 6 (row.info >>> 16)
  change At (a := a) l u1 326 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 322,
    fetchWidth (address l.actualEntry 322) 322,[]⟩] u0 u1 at r0
  rw [← e.located.entry] at r0
  have h1 : HasWord u1 6 (row.info >>> 16) := word_set (validReg _ (by decide)) _
  obtain ⟨mv1,p2⟩ := one_andi e (off := 326) p1 (src := 6) (dst := 6) (by decide +kernel)
    (inst326 u1 (e.controls _ p1.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h1 255 rfl
  let u2 := regStep l.actualEntry 326 u1 6 (recordSpace row)
  change At (a := a) l u2 330 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 326,
    fetchWidth (address l.actualEntry 326) 326,[]⟩] u1 u2 at r1
  rw [← e.located.entry] at r1
  have h2 : HasWord u2 6 (recordSpace row) := word_set (validReg _ (by decide)) _
  have space : HasWord u2 18 q.space := (act.space.regKeep (by decide)).regKeep (by decide)
  have br := one_branch e p2 (lhs := 6) (rhs := 18) (target := 274) (by decide +kernel)
    (inst330 u2 (e.controls _ p2.frame).2.2)
    .ne (-56) _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    h2 space rfl (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq] at br
  by_cases take : recordSpace row ≠ q.space
  · rw [if_pos take,if_pos take] at br
    rw [if_pos take]
    obtain ⟨mv,pc⟩ := br
    let t := jumpStep l.actualEntry 330 u2 (address l.actualEntry 274)
    have r2 := mv.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 330,
      fetchWidth (address l.actualEntry 330) 330,[]⟩] u2 t at r2
    rw [← e.located.entry] at r2
    refine ⟨t,r0.append (r1.append r2),⟨⟨⟨pc,?_,?_,?_,?_,?_,?_,?_⟩,h.cursor.sweep.bank,?_,?_⟩,?_⟩,?_,?_⟩
    all_goals apply jump_keeps _ (by decide) (by decide)
    all_goals iterate 2 (apply HasWord.regKeep _ (by decide))
    · exact act.sp
    · exact act.arena
    · exact act.ranges
    · exact act.space
    · exact act.count
    · exact act.delay
    · exact act.connection
    · exact h.cursor.sweep.batch
    · exact h.cursor.sweep.selected
    · exact h.cursor.index
    · exact h.ptr
    · exact h.info
  · rw [if_neg take,if_neg take] at br
    rw [if_neg take]
    obtain ⟨mv,pc⟩ := br
    let t := skipStep l.actualEntry 330 u2
    have r2 := mv.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 330,
      fetchWidth (address l.actualEntry 330) 330,[]⟩] u2 t at r2
    rw [← e.located.entry] at r2
    refine ⟨t,r0.append (r1.append r2),⟨⟨⟨pc,?_,?_,?_,?_,?_,?_,?_⟩,h.cursor.sweep.bank,?_,?_⟩,?_⟩,?_,?_⟩
    all_goals apply skip_keeps _ (by decide) (by decide)
    all_goals iterate 2 (apply HasWord.regKeep _ (by decide))
    · exact act.sp
    · exact act.arena
    · exact act.ranges
    · exact act.space
    · exact act.count
    · exact act.delay
    · exact act.connection
    · exact h.cursor.sweep.batch
    · exact h.cursor.sweep.selected
    · exact h.cursor.index
    · exact h.ptr
    · exact h.info

end Quic.OnAck.RISCV64
