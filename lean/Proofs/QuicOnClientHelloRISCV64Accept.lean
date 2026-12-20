import Proofs.QuicOnClientHelloRISCV64SizedKey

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

def relativeLog (b : Buffers) : List Event :=
  [⟨address b.entry 1358,fetchWidth (address b.entry 1358) 1358,[]⟩,
   ⟨address b.entry 1362,fetchWidth (address b.entry 1362) 1362,[]⟩]

theorem relativeScope (e : Loaded l a) : Scoped .linuxRV a.b (relativeLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 1358)
    (by change 1358 + _ ≤ 1482;have := (fw 1358).2;omega) (fw 1358).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 1362)
    (by change 1362 + _ ≤ 1482;have := (fw 1362).2;omega) (fw 1362).1 noAccess) ?_
  exact .empty

open Quic.Put24.Contract (Profile)

def acceptLog (_p : Profile) (b : Buffers) (key : Share) :=
  keyLengthLog b key ++ relativeLog b

theorem acceptCost (p : Profile) (b : Buffers) (key : Share) :
    (acceptLog p b key).length ≤ 12 := by
  unfold acceptLog keyLengthLog
  split <;> exact Nat.le_of_ble_eq_true rfl

theorem acceptRun (e : Loaded l a) (c : Children RAMMachine) {key : Share}
    (h : FlagsAt l a s 1344 q mark) (someKey : q.share = some key) (params : q.params = some payload)
    (shape : (key.group = 29 ∧ key.count = 32) ∨ (key.group = 23 ∧ key.count = 65)) :
    ∃ t, Route engine .linuxRV a.b c ((acceptLog .linuxRV a.b key).map Observation.step) s t ∧
      Selected l a t mark payload (.accept key) := by
  obtain ⟨u,pre,g,len⟩ := keyLengthRun e c h someKey shape
  have f := g.exit
  have p0 := f.pc
  have ptr := g.key
  have grp := g.group
  rw [chosenKey,someKey] at ptr
  rw [chosenGroup,someKey] at grp
  obtain ⟨r0,p1⟩ := one_sub e p0 (lhs := 22) (rhs := 25) (dst := 22)
    (by decide +kernel) (inst1358 u (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall]) _ _ ptr g.base rfl
  let v := regStep l.actualEntry 1358 u 22 (keyWord a.b (.accept key))
  change At (a := a) l v 1362 at p1
  have out : HasWord v 22 (keyWord a.b (.accept key)) := word_set (validReg _ (by decide)) _
  have keep {j w} (live : j ∈ [2,9,18,23,24]) (old : HasWord u j w) : HasWord v j w := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at live
    rcases live with rfl|rfl|rfl|rfl|rfl <;> exact old.regKeep (by decide)
  obtain ⟨r1,p2⟩ := one_jal e p1 (dest := 1388) (by decide +kernel)
    (inst1362 v (e.controls _ p1.frame).2.1) 26 rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have events : [observe (address l.actualEntry 1358) 1358 u,observe (address l.actualEntry 1362) 1362 v] =
      relativeLog a.b := by rw [relativeLog,e.located.entry];rfl
  have path := r0.path.append r1.path
  change Path engine .linuxRV a.b [_,_] u _ at path
  rw [events] at path
  rw [acceptLog,List.map_append]
  exact ⟨_,pre.append (.block path (relativeScope e)),⟨p2,(keep (by decide) f.sp).jump,f.bank⟩,
    g.outside,g.deferred _ params,(keep (by decide) g.conn).jump,(keep (by decide) g.tls).jump,
    out.jump,(keep (by decide) grp).jump,(keep (by decide) len).jump,g.params _ params⟩

end Quic.OnClientHello.RISCV64
