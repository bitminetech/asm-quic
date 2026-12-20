import Proofs.QuicOnClientHelloRISCV64PayloadSites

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
variable {q : Offers} {mark cur : Address} {xs : Wire} {tag n : Nat}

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

def payloadFitLog (b : Buffers) : List Event :=
  [⟨address b.entry 578,fetchWidth (address b.entry 578) 578,[]⟩,
   ⟨address b.entry 582,fetchWidth (address b.entry 582) 582,[]⟩]

theorem payloadFitScope (e : Loaded l a) : Scoped .linuxRV a.b (payloadFitLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 578)
    (by change 578 + _ ≤ 1482;have := (fw 578).2;omega) (fw 578).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 582)
    (by change 582 + _ ≤ 1482;have := (fw 582).2;omega) (fw 582).1 noAccess) ?_
  exact .empty

theorem fitPayload (e : Loaded l a) (c : Children RAMMachine)
    (h : ValueAt l a s 578 cur xs q mark n) (key : TagAt a s tag) :
    ∃ t, Route engine .linuxRV a.b c ((payloadFitLog a.b).map Observation.step) s t ∧
      ValueAt l a t (if xs.length < n then 1412 else 586) cur xs q mark n ∧
      TagAt a t tag := by
  have g := h.scan
  have f := g.exit
  have count : (BitVec.ofNat 64 n).toNat = n := by
    have := h.bound
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  obtain ⟨r0,p1⟩ := one_sub e f.pc (lhs := 20) (rhs := 10) (dst := 5)
    (by decide +kernel) (inst578 s (e.controls _ f.pc.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ g.limit h.next rfl
  let u := regStep l.actualEntry 578 s 5 (a.b.stop-cur)
  change At (a := a) l u 582 at p1
  have g1 : ScanAt l a u 582 q mark := g.afterReg p1 (by decide)
  have diff : HasWord u 5 (a.b.stop-cur) := word_set (validReg _ (by decide)) _
  have value : HasWord u 11 (BitVec.ofNat 64 n) := h.value.regKeep (by decide)
  have next : HasWord u 10 cur := h.next.regKeep (by decide)
  have cmp := one_bltu e p1 (lhs := 5) (rhs := 11) (target := 1412)
    (by decide +kernel) (inst582 u (e.controls _ p1.frame).2.2) 830 _ _
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) diff value rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have events : [observe (address l.actualEntry 578) 578 s,observe (address l.actualEntry 582) 582 u] =
      payloadFitLog a.b := by rw [← e.located.entry];rfl
  have path := r0.path.append cmp.1.path
  change Path engine .linuxRV a.b [_,_] s _ at path
  rw [events] at path
  have run := Route.block (c := c) path (payloadFitScope e)
  rw [h.input.remaining,count] at cmp run
  by_cases large : xs.length < n
  · simp only [decide_eq_true_eq,if_pos large] at cmp run ⊢
    let t := jumpStep l.actualEntry 582 u (address l.actualEntry 1412)
    have same : bytes a t = bytes a s := bytes_mem_congr rfl
    refine ⟨t,run,⟨g1.jump cmp.2,?_,next.jump,value.jump,h.bound⟩,?_⟩
    · rw [same];exact h.input
    · unfold TagAt;rw [same];exact key
  · simp only [decide_eq_true_eq,if_neg large] at cmp run ⊢
    let t := skipStep l.actualEntry 582 u
    have same : bytes a t = bytes a s := bytes_mem_congr rfl
    refine ⟨t,run,⟨g1.skip cmp.2,?_,next.skip,value.skip,h.bound⟩,?_⟩
    · rw [same];exact h.input
    · unfold TagAt;rw [same];exact key

end Quic.OnClientHello.RISCV64
