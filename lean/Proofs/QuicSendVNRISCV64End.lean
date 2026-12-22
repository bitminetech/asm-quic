import Proofs.QuicSendVNRISCV64Finish
noncomputable section
namespace Quic.SendVN.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.SendVN.Registered

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y src : Address}

def setupLog (p : Placement) (base : Address) (s : RAMMachine) :=
  acceptLog base s ++ (routeLog base (stack s) (data p s) (pointers s) ++ drawLog base)

theorem setupBound (p : Placement) (base : Address) (s : RAMMachine) :
    (setupLog p base s).length ≤ 256 := by
  have := copyLength base (stack s) (data p s) ((pointers s).event+24) 102 24 32 (by decide)
  simp only [setupLog,acceptLog,routeLog,socketLog,drawLog,List.length_append,List.length_cons,List.length_nil]
  omega

theorem finishBound (e : Entry p base s perm) :
    (finishLog base (stack s) (data p s) (pointers s)).length ≤ 528 := by
  have := copyLength base (stack s) (data p s) (data p s).scid 232 70 (data p s).s
    (by have := e.geometry.sBound;omega)
  have := copyLength base (stack s) (data p s) (data p s).dcid 316 (71+(data p s).s) (data p s).d
    (by have := e.geometry.dBound;omega)
  simp only [finishLog,leadLog,sourceLog,destLog,versionLog,restoreLog,List.length_append,
    List.length_cons,List.length_nil,List.length_map,List.length_range]
  omega

def successLog (p : Placement) (base : Address) (s : RAMMachine)
    (enter : List Event) (rounds : List Quic.Random.RISCV64.Round) (leave : List Event) : SuccessLog :=
  ⟨setupLog p base s,enter,rounds,leave,finishLog base (stack s) (data p s) (pointers s)⟩

theorem sameSuccess {enter rounds leave} (pub : Public p s t) :
    successLog p base s enter rounds leave = successLog p base t enter rounds leave := by
  simp only [successLog,setupLog,acceptLog,stack,pub.1,pub.2.1,pub.2.2.1]

structure Approach (p : Placement) (base : Address) (s u t : RAMMachine) : Prop where
  path : Path base u (setupLog p base s) t
  drawing : Draw p base s t

theorem approach (e : Entry p base s perm) (h : Prepared p base s t) (r : Returned p base s u)
    (done : Quic.Action.Registered.Completed (keyAt p base s) 1 (view p t).byteAt (view p u).byteAt)
    (fit : (keyAt p base s).fits) : ∃ v, Approach p base s u v := by
  obtain ⟨a,l,pos,f,ev,res⟩ := accepted e h r done fit
  obtain ⟨b,x,j⟩ := route e pos f ev res
  obtain ⟨v,y,g⟩ := draw e j
  exact ⟨v,l.trans (x.trans y),g⟩

theorem Approach.sent (h : Approach p base s u t) (e : Entry p base s perm) {enter rounds leave}
    (run : Quic.Random.RISCV64.Run p (randomPC base) t enter rounds leave) :
    Sent p base s u (successLog p base s enter rounds leave) := by
  obtain ⟨v,call,r⟩ := back (log:=successLog p base s enter rounds leave) e h.drawing run
  obtain ⟨z,path,out⟩ := finish e r
  exact ⟨t,v,z,h.path,setupBound _ _ _,call,path,finishBound e,out⟩

end Quic.SendVN.RISCV64
