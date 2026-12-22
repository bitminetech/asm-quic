import Proofs.QuicMessageHashRISCV64Restore

noncomputable section
namespace Quic.MessageHash.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.MessageHash.Registered

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}

def suffixLog (base a sp : Address) :=
  headerLog base a ++ (prepareLog base sp ++ (checkLog base sp ++
    ((List.range 32).flatMap (loopLog base a) ++ (exitLog base a ++ restoreLog base sp))))

theorem compose (e : Entry p base s perm) (path : Path base s (prefixLog base (stack s)) t)
    (entered : Entered p base s t) {pre body post}
    (run : Native.Run p (hashPC base) t pre body post) :
    Run p base s perm ⟨prefixLog base (stack s),pre,body,post,suffixLog base (tls s) (stack s)⟩ := by
  obtain ⟨u,r⟩ := toOutput run
  obtain ⟨a,p1,f⟩ := headerPath e (resumed e entered r)
  obtain ⟨b,p2,g⟩ := prepare e f
  obtain ⟨c,p3,h⟩ := checks e g
  obtain ⟨d,p4,i⟩ := transfer e h (Nat.le_refl 32)
  obtain ⟨j,p5,k⟩ := commitPath e i
  obtain ⟨out,p6,ret⟩ := restorePath e k
  exact ⟨t,u,out,path,rfl,entered.hashEntry e,entered.countEq e,r,
    p1.trans (p2.trans (p3.trans (p4.trans (p5.trans p6)))),rfl,ret⟩

theorem equal (base : Address) : EqualAt base := by
  intro p s t ra rb e f pub
  obtain ⟨a,q,h⟩ := enter e
  obtain ⟨b,w,g⟩ := enter f
  have sp : stack s = stack t := congrArg (fun x => x-128) pub.1
  have publicRegs : PublicEquivalent a b := by
    unfold PublicEquivalent
    rw [h.pc,g.pc,h.spEq,g.spEq,sp,h.tlsEq,g.tlsEq,pub.2.1,h.linkEq,g.linkEq]
    exact ⟨rfl,rfl,rfl,rfl⟩
  obtain ⟨pre,body,post,x,y⟩ := Native.equal (hashPC base) p a b ra rb
    (h.hashEntry e) (g.hashEntry f) publicRegs ((h.countEq e).trans (pub.2.2.2.trans (g.countEq f).symm))
  refine ⟨_,compose e q h x,?_⟩
  rw [sp,pub.2.1]
  exact compose f w g y

#print axioms equal
end Quic.MessageHash.RISCV64
