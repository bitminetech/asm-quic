import Proofs.QuicStreamTellRISCV64CreditKey
import Proofs.QuicStreamTellRISCV64Partial
import Proofs.QuicStreamTellNotify
import Proofs.QuicStreamTellRetained

noncomputable section
namespace Quic.StreamTell.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamTell.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 16000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {j : NoticeSite} {slots : List (Nat × Address)}

variable {q : Request} {state : Quic.StreamTell.State} {t : RAMMachine} {es : RoomLog}

open Quic.StreamFree.Registered (wordAt)

variable {x : Segment} {xs : List Segment}

variable {inner : Load .linuxRV} {n count : Nat}

open Quic.HeapAlloc (Heap Block)
open Quic.HeapFree (allocatedBlock)

variable {initial : Bytes} {start : Nat} {rest : Children RAMMachine}
    {rs : RoomLog} {ys : StreamLog} {block : Block}

open Quic.StreamFree (Shape shape advance)

variable {tx : List Nat} {top : Shape}

variable {f : Late}

theorem AtCredit.granted (k : AtCredit a m s) (e : Loaded l a) (z : CreditImage a)
    (view : Snapshot a.b m q state) (ok : Quic.StreamCredit.valid q.windows state.credit) :
    Quic.StreamCredit.RISCV64.Loaded (a.calls (creditSite .linuxRV)) (creditGuest a s) := by
  have g := e.geometry
  have base := creditEntry e
  have key := k.key e view
  change Quic.StreamCredit.RISCV64.publicKey (a.calls (creditSite .linuxRV)) (creditGuest a s) = _ at key
  have geo := z.span.geometry g e.located e.link e.incoming.1 ok
  have ret := creditReturn g e.located e.link e.incoming.1
  have top : Profile.linuxRV.stack = 0 := by rfl
  rw [top] at ret
  have back : (a.b.code .linuxRV).Contains (continuation (a.calls (creditSite .linuxRV))) :=
    ⟨ret.1,by have := ret.2;change _ + 4 ≤ _ at this;omega⟩
  have jump := k.launched.link
  rw [resume_eq e] at jump
  have frame := k.launched.frame
  have pf := frame.platform
  obtain ⟨misa,super,config,user,_⟩ := e.live _ pf
  obtain ⟨status,mode,ms,mprv,tr⟩ := e.translation _ pf.regs
  have wr (v) (hv : v ∈ Quic.StreamCredit.writeAddresses (creditArgs a.b)) : canWrite a.b v 8 :=
    ⟨by decide,(g.creditWrite hv).2,.inl (g.creditWrite hv).1⟩
  refine ⟨creditLink e.link,?_,k.launched.pc.trans (congrArg some base.symm),jump,k.launched.sp,
    k.config,k.connection,k.stream,user,⟨status,ms,mprv⟩,?_,misa,super,config,?_,g.nested_aligned,
    ?_,e.executable _ back,?_,?_,z.read _ pf,z.write _ pf,fun _ _ _ _ => rfl,?_,?_,?_⟩
  · rw [key];exact geo
  · intro t agree
    obtain ⟨_,mode,_,_,tr⟩ := e.translation t (fun j hj =>
      (pf.regs j hj).trans (agree j fun bad => hj (.inl (.inl bad))))
    exact ⟨mode,tr⟩
  · rw [base];exact z.aligned
  · rw [creditResume,show creditSite .linuxRV = Call.credit.index .linuxRV from rfl,Call.credit.afterCall e.incoming.1 e.located e.link]
    change (a.b.entry+730).toNat%2 = 0
    have := e.aligned
    rw [BitVec.toNat_add,show (730 : BitVec 64).toNat = 730 from rfl,Nat.mod_mod_of_dvd _ (show 2 ∣ 2^64 by decide)]
    omega
  · rw [key,creditResume];exact z.span.apart _ back
  · rw [base];exact z.fetch _ pf
  · exact fun v hv => e.writeLinear v 8 (wr v hv)
  · intro v hv j hj
    change ¬a.footprint (a.physical v + BitVec.ofNat 64 j).toNat
    rw [← e.writeLinear v 8 (wr v hv) j hj]
    exact e.writesApart v 8 (wr v hv) j hj
  · intro v hv i outside j hj eq
    apply outside
    have lin := e.writeLinear v 8 (wr v hv) j hj
    have ad := e.writeInjective v i 8 (wr v hv) j hj (lin.trans eq.symm)
    rw [← ad]
    exact offset_in (subvalid g.state (g.creditWrite hv).1) (a := v) (w := 8)
      ⟨Nat.le_refl _,Nat.le_refl _⟩ hj

end Quic.StreamTell.RISCV64
