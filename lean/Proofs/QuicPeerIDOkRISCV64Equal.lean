import Proofs.QuicPeerIDOkRISCV64Logs


noncomputable section
namespace Quic.PeerIDOk.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.PeerIDOk.Registered

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y : Address}

theorem shortRun (e : Entry p base s perm) (small : size p s ≤ 42) :
    Run p base s (beforeLog p base s) [] (afterLog p base s) := by
  obtain ⟨v,q,f⟩ := copy e
  rw [if_pos small] at f
  obtain ⟨w,r,g⟩ := identity e f small
  obtain ⟨out,a,h⟩ := check e g
  refine ⟨w,w,out,?_,beforeBound e,?_,?_,afterBound _ _ _,h⟩
  · rw [beforeLog,if_pos small];exact q.trans r
  · rw [if_pos small];exact ⟨rfl,rfl⟩
  · rw [afterLog,if_pos small];exact a

theorem longStart (e : Entry p base s perm) (large : ¬ size p s ≤ 42) :
    ∃ t, Path base s (beforeLog p base s) t ∧ Entered p base s t := by
  obtain ⟨v,q,f⟩ := copy e
  rw [if_neg large] at f
  obtain ⟨w,r,g⟩ := tagged e f
  obtain ⟨t,a,h⟩ := enter e g
  rw [beforeLog,if_neg large]
  exact ⟨t,q.trans (r.trans a),h⟩

theorem longRun (e : Entry p base s perm) (large : ¬ size p s ≤ 42)
    (path : Path base s (beforeLog p base s) t) (g : Entered p base s t) :
    Run p base s (beforeLog p base s) (trace p base s t perm) (afterLog p base s) := by
  obtain ⟨u,a⟩ := middle e g
  obtain ⟨v,b,f⟩ := longID e g a large
  obtain ⟨out,c,h⟩ := check e f
  refine ⟨t,u,out,path,beforeBound e,?_,?_,afterBound _ _ _,h⟩
  · rw [if_neg large];exact a
  · rw [afterLog,if_neg large];exact b.trans c

theorem equal (base : Address) : EqualAt base := by
  intro p s t r q e f pub
  have sz := pub.2.2.2.1
  by_cases small : size p s ≤ 42
  · refine ⟨_,_,_,shortRun e small,?_⟩
    rw [beforePublic pub,afterPublic pub]
    exact shortRun f (by omega)
  · have large : ¬ size p t ≤ 42 := by omega
    obtain ⟨v,a,g⟩ := longStart e small
    obtain ⟨w,b,h⟩ := longStart f large
    refine ⟨_,_,_,longRun e small a g,?_⟩
    rw [beforePublic pub,afterPublic pub,sameTrace e f g h pub]
    exact longRun f large b h

#print axioms equal
end Quic.PeerIDOk.RISCV64
