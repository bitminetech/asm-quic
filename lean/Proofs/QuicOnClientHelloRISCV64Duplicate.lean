import Proofs.QuicOnClientHelloRISCV64MarkSites

noncomputable section
namespace Quic.OnClientHello.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnClientHello.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.TPRead (Wire)
variable {q : Offers} {mark cur : Address} {payload xs : Wire}

def duplicateLog (b : Buffers) : List Event :=
  [⟨address b.entry 1292,fetchWidth (address b.entry 1292) 1292,[]⟩,
   ⟨address b.entry 1296,fetchWidth (address b.entry 1296) 1296,[]⟩]

theorem duplicateScope (e : Loaded l a) : Scoped .linuxRV a.b (duplicateLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 1292)
    (by change 1292 + _ ≤ 1482;have := (fw 1292).2;omega) (fw 1292).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 1296)
    (by change 1296 + _ ≤ 1482;have := (fw 1296).2;omega) (fw 1296).1 noAccess) ?_
  exact .empty

structure MarkAt (l : Load .linuxRV) (a : Invocation) (s : RAMMachine) (off : Nat) (cur : Address) (payload xs : Wire)
    (q : Offers) (mark : Address) : Prop where
  loop : LoopAt l a s off (endOf cur payload) xs q mark
  input : Span a.b (bytes a s) cur (payload ++ xs)
  start : HasWord s 10 cur
  last : HasWord s 5 (endOf cur payload)

theorem ScanAt.jump {off next : Nat} (g : ScanAt l a s off q mark)
    (pc : At (a := a) l (jumpStep l.actualEntry off s (address l.actualEntry next)) next) :
    ScanAt l a (jumpStep l.actualEntry off s (address l.actualEntry next)) next q mark := by
  have mem : bytes a (jumpStep l.actualEntry off s (address l.actualEntry next)) = bytes a s :=
    bytes_mem_congr rfl
  refine ⟨⟨pc,g.exit.sp.jump,g.exit.bank⟩,?_,?_,g.conn.jump,g.limit.jump,g.work.jump,g.tls.jump,g.base.jump,
    g.key.jump,g.group.jump,g.flags.jump,?_⟩
  · rw [mem];exact g.outside
  · rw [mem];exact g.deferred
  · rw [mem];exact g.params

theorem MarkAt.jump {off next : Nat}
    (h : MarkAt l a s off cur payload xs q mark)
    (pc : At (a := a) l (jumpStep l.actualEntry off s (address l.actualEntry next)) next) :
    MarkAt l a (jumpStep l.actualEntry off s (address l.actualEntry next)) next cur payload xs q mark := by
  have mem : bytes a (jumpStep l.actualEntry off s (address l.actualEntry next)) = bytes a s := bytes_mem_congr rfl
  refine ⟨⟨h.loop.scan.jump pc,?_,h.loop.cursor.jump⟩,?_,h.start.jump,h.last.jump⟩
  · rw [mem];exact h.loop.input
  · rw [mem];exact h.input

theorem ScanAt.skip {off next : Nat} (g : ScanAt l a s off q mark)
    (pc : At (a := a) l (skipStep l.actualEntry off s) next) :
    ScanAt l a (skipStep l.actualEntry off s) next q mark := by
  have mem : bytes a (skipStep l.actualEntry off s) = bytes a s :=
    bytes_mem_congr rfl
  refine ⟨⟨pc,g.exit.sp.skip,g.exit.bank⟩,?_,?_,g.conn.skip,g.limit.skip,g.work.skip,g.tls.skip,g.base.skip,
    g.key.skip,g.group.skip,g.flags.skip,?_⟩
  · rw [mem];exact g.outside
  · rw [mem];exact g.deferred
  · rw [mem];exact g.params

theorem MarkAt.skip {off next : Nat}
    (h : MarkAt l a s off cur payload xs q mark)
    (pc : At (a := a) l (skipStep l.actualEntry off s) next) :
    MarkAt l a (skipStep l.actualEntry off s) next cur payload xs q mark := by
  have mem : bytes a (skipStep l.actualEntry off s) = bytes a s := bytes_mem_congr rfl
  refine ⟨⟨h.loop.scan.skip pc,?_,h.loop.cursor.skip⟩,?_,h.start.skip,h.last.skip⟩
  · rw [mem];exact h.loop.input
  · rw [mem];exact h.input

theorem duplicate (e : Loaded l a) (c : Children RAMMachine)
    (h : PayloadAt l a s 1292 cur payload xs q mark 57) :
    ∃ t, Route engine .linuxRV a.b c ((duplicateLog a.b).map Observation.step) s t ∧
      MarkAt l a t (if q.params.isSome then 1412 else 1298) cur payload xs q mark := by
  have g := h.loop.scan
  have f := g.exit
  obtain ⟨r0,p1⟩ := one_andi e f.pc (src := 21) (dst := 11)
    (by decide +kernel) (inst1292 s (e.controls _ f.pc.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ g.flags 16 rfl
  let u := regStep l.actualEntry 1292 s 11 (indicators q &&& 16)
  change At (a := a) l u 1296 at p1
  have g1 : ScanAt l a u 1296 q mark := g.afterReg p1 (by decide)
  have bit : HasWord u 11 (indicators q &&& 16) := word_set (validReg _ (by decide)) _
  have br := one_branch e p1 (lhs := 11) (rhs := 0) (target := 1412)
    (by decide +kernel) (inst1296 u (e.controls _ p1.frame).2.1) .ne 116 _ 0
    (.inr (validReg _ (by decide))) (.inl rfl) bit rfl rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have events : [observe (address l.actualEntry 1292) 1292 s,observe (address l.actualEntry 1296) 1296 u] =
      duplicateLog a.b := by rw [← e.located.entry];rfl
  have path := r0.path.append br.1.path
  change Path engine .linuxRV a.b [_,_] s _ at path
  rw [events] at path
  have run := Route.block (c := c) path (duplicateScope e)
  have flag : (indicators q &&& 16) ≠ 0 ↔ q.params.isSome = true := by
    rw [mask_params]
    cases q.params.isSome <;> decide
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,flag] at br run
  have start : HasWord u 10 cur := h.start.regKeep (by decide)
  have last : HasWord u 5 (endOf cur payload) := h.last.regKeep (by decide)
  have cursor : HasWord u 19 (endOf cur payload) := h.loop.cursor.regKeep (by decide)
  have data : MarkAt l a u 1296 cur payload xs q mark :=
    ⟨⟨g1,h.loop.input,cursor⟩,h.input,start,last⟩
  by_cases same : q.params.isSome = true
  · simp only [if_pos same] at br run ⊢
    exact ⟨_,run,data.jump br.2⟩
  · simp only [if_neg same] at br run ⊢
    exact ⟨_,run,data.skip br.2⟩

end Quic.OnClientHello.RISCV64
