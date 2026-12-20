import Proofs.QuicOnClientHelloRISCV64RetryTest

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

structure Candidate (l : Load .linuxRV) (a : Invocation) (s : RAMMachine) (mark : Address) (payload : Wire) (q : Offers) (pc groupId : Nat) : Prop where
  exit : ExitAt l a s pc
  outside : Unpublished .linuxRV a.b (bytes a a.initial) (bytes a s)
  data : ∃ tail, Span a.b (bytes a s) mark (payload ++ tail)
  conn : HasWord s 9 a.b.connection
  tls : HasWord s 18 a.b.tls
  key : HasWord s 22 0
  group : HasWord s 24 (BitVec.ofNat 64 groupId)
  length : HasWord s 23 0
  flags : HasWord s 21 (indicators q)
  params : wordAt (bytes a s) (cell .linuxRV a.b 152) = mark ∧
    wordAt (bytes a s) (cell .linuxRV a.b 160) = endOf mark payload

variable {groupId : Nat}

theorem Candidate.selected (h : Candidate l a s mark payload q 1388 groupId) :
    Selected l a s mark payload (.retry groupId) :=
  ⟨h.exit,h.outside,h.data,h.conn,h.tls,h.key,h.group,h.length,h.params⟩

def seedLog (b : Buffers) : List Event :=
  [⟨address b.entry 1370,fetchWidth (address b.entry 1370) 1370,[]⟩,
   ⟨address b.entry 1372,fetchWidth (address b.entry 1372) 1372,[]⟩]

theorem seedScope (e : Loaded l a) : Scoped .linuxRV a.b (seedLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 1370)
    (by change 1370 + _ ≤ 1482;have := (fw 1370).2;omega) (fw 1370).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 1372)
    (by change 1372 + _ ≤ 1482;have := (fw 1372).2;omega) (fw 1372).1 noAccess) ?_
  exact .empty

theorem seed (e : Loaded l a) (c : Children RAMMachine)
    (h : FlagsAt l a s 1370 q mark)
    (none : q.share = Option.none) (params : q.params = some payload) :
    ∃ t, Route engine .linuxRV a.b c ((seedLog a.b).map Observation.step) s t ∧
      Candidate l a t mark payload q 1374 29 := by
  have v := h.scan
  have f := v.exit
  have key := v.key
  rw [chosenKey,none] at key
  have p0 := f.pc
  obtain ⟨r0,p1⟩ := one_addi e p0 (src := 0) (dst := 23)
    (by decide +kernel) (inst1370 s (e.controls _ p0.frame).2.1)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall]) 0 rfl 0 rfl
  let u := regStep l.actualEntry 1370 s 23 0
  change At (a := a) l u 1372 at p1
  obtain ⟨r1,p2⟩ := one_addi e p1 (src := 0) (dst := 24)
    (by decide +kernel) (inst1372 u (e.controls _ p1.frame).2.1)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall]) 0 rfl 29 rfl
  let t := regStep l.actualEntry 1372 u 24 29
  change At (a := a) l t 1374 at p2
  have path : Path engine .linuxRV a.b (seedLog a.b) s t := by
    rw [seedLog,e.located.entry]
    exact r0.path.append r1.path
  have keep {j w} (live : j ∈ [2,9,18,21,22]) (old : HasWord s j w) : HasWord t j w := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at live
    rcases live with rfl|rfl|rfl|rfl|rfl <;> apply HasWord.regKeep _ (by decide) <;>
      exact old.regKeep (by decide)
  have len : HasWord t 23 0 := by
    apply HasWord.regKeep _ (by decide)
    exact word_set (validReg _ (by decide)) _
  exact ⟨_,.block path (seedScope e),⟨p2,keep (by decide) f.sp,f.bank⟩,v.outside,
    v.deferred _ params,keep (by decide) v.conn,keep (by decide) v.tls,keep (by decide) key,
    word_set (validReg _ (by decide)) _,len,keep (by decide) v.flags,v.params _ params⟩

def fallbackLog (b : Buffers) : List Event :=
  [⟨address b.entry 1380,fetchWidth (address b.entry 1380) 1380,[]⟩]

theorem fallbackScope (e : Loaded l a) : Scoped .linuxRV a.b (fallbackLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 1380)
    (by change 1380 + _ ≤ 1482;have := (fw 1380).2;omega) (fw 1380).1 noAccess) ?_
  exact .empty

theorem fallback (e : Loaded l a) (c : Children RAMMachine)
    (h : Candidate l a s mark payload q 1380 29) :
    ∃ t, Route engine .linuxRV a.b c ((fallbackLog a.b).map Observation.step) s t ∧
      Candidate l a t mark payload q 1382 23 := by
  have v := h
  have f := v.exit
  have p0 := f.pc
  obtain ⟨r0,p1⟩ := one_addi e p0 (src := 0) (dst := 24)
    (by decide +kernel) (inst1380 s (e.controls _ p0.frame).2.1)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall]) 0 rfl 23 rfl
  let t := regStep l.actualEntry 1380 s 24 23
  change At (a := a) l t 1382 at p1
  have path : Path engine .linuxRV a.b (fallbackLog a.b) s t := by
    rw [fallbackLog,e.located.entry]
    exact r0.path
  have keep {j w} (live : j ∈ [2,9,18,21,22,23]) (old : HasWord s j w) : HasWord t j w := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at live
    rcases live with rfl|rfl|rfl|rfl|rfl|rfl <;>
      exact old.regKeep (by decide)
  have len : HasWord t 23 0 := by
    exact keep (by decide) v.length
  exact ⟨_,.block path (fallbackScope e),⟨p1,keep (by decide) f.sp,f.bank⟩,v.outside,
    v.data,keep (by decide) v.conn,keep (by decide) v.tls,keep (by decide) v.key,
    word_set (validReg _ (by decide)) _,len,keep (by decide) v.flags,v.params⟩

end Quic.OnClientHello.RISCV64
