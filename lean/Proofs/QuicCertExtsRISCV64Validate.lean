import Proofs.QuicCertExtsRISCV64ScanBytes

noncomputable section
namespace Quic.CertExts.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.CertExts.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}



open EthLib.Serialization

def keyLog (b : Buffers) (pos : Nat) (x : Input) :=
  if x.size = 0 then widthLog b
  else (widthLog b ++ seedLog b) ++ seriesLog b pos 0 x.data.toList

theorem keyBound (b : Buffers) (pos : Nat) (x : Input) :
    (keyLog b pos x).length ≤ 10 + 12*x.size := by
  have first : (widthLog b).length = 3 := rfl
  have second : (seedLog b).length = 4 := rfl
  have body := seriesBound b pos 0 x.data.toList
  rw [Array.length_toList] at body
  change (seriesLog b pos 0 x.data.toList).length ≤ 12*x.size+2 at body
  unfold keyLog
  split
  · omega
  · rw [List.length_append,List.length_append];omega

theorem checkKey (e : Loaded load a) {i n pos stop : Nat} {o : Der.Value}
    (w : Window a.b (original a) pos o.content) (small : o.content.size ≤ 2048)
    (tag : o.tag = 6)
    (c : Ready a s 186 i n) (lim : HasWord s 20 (BitVec.ofNat 64 stop))
    (vals : Values s o.tag.toNat pos (pos+o.content.size)) :
    ∃ t, Runs a (keyLog a.b pos o.content) s t ∧ Scoped .linuxRV a.b (keyLog a.b pos o.content) ∧
      Work .linuxRV a.b (bytes a s) (bytes a t) ∧
      (if oidOK o then Scanned a t pos o.content.size stop n (packed o.content.data.toList)
        else Live a t 562) := by
  obtain ⟨u,run,delta,h⟩ := widthTest e c lim vals small
  unfold keyLog oidOK
  by_cases zero : o.content.size = 0
  · rw [if_pos zero] at h
    rw [if_pos zero]
    simp only [zero,beq_self_eq_true,Bool.not_true,Bool.and_false,Bool.false_and,
      Bool.false_eq_true,if_false]
    exact ⟨u,run,widthScope e,delta,h.ready.active⟩
  · rw [if_neg zero] at h
    rw [if_neg zero]
    obtain ⟨v,init,deltav,ready⟩ := seed e h
    have len : o.content.data.toList.length = o.content.size := Array.length_toList
    have pc : seriesPC o.content.data.toList = 204 := by
      rw [seriesPC,if_neg (fun eq => zero (len.symm.trans (by rw [eq];rfl)))]
    rw [←pc] at ready
    obtain ⟨t,body,permittedBody,mem,answer⟩ := scanSeries e w.series (by rw [len]) ready
    have path := (run.append init).append body
    have scope := ((widthScope e).append (seedScope e)).append permittedBody
    have diff : Work .linuxRV a.b (bytes a s) (bytes a t) := by
      rw [mem]; exact ChangedWithin.chain delta deltav
    have nonzero : (o.content.size == 0) = false := by simpa using zero
    simp only [tag,beq_self_eq_true,Bool.true_and,nonzero,Bool.not_false]
    exact ⟨t,path,scope,diff,answer⟩

theorem checkOID (e : Loaded load a) {base n : Nat} {item oid : Der.Header} {x : Input}
    (c : OidEntry a s base n item oid)
    (w : Window a.b (original a) (base+ item.start) x) (small : x.size ≤ 2048)
    (pick : next x 0 = some oid) (tag : oid.tag = 6) :
    let o := oid.value x
    let pos := base+ item.start+oid.start
    ∃ t, Runs a (keyLog a.b pos o.content) s t ∧ Scoped .linuxRV a.b (keyLog a.b pos o.content) ∧
      Work .linuxRV a.b (bytes a s) (bytes a t) ∧
      (if oidOK o then Scanned a t pos o.content.size (base+ item.stop) n (packed o.content.data.toList)
        else Live a t 562) := by
  obtain ⟨_,_,lo,hi⟩ := next_bounds small pick
  have sz := (sizes small pick).2
  refine checkKey e (o := oid.value x) (w.value small pick) (by omega) tag c.ready c.limit ?_
  rw [sz,show base+ item.start+oid.start+(oid.stop-oid.start) = base+ item.start+oid.stop by omega]
  exact c.values

end Quic.CertExts.RISCV64
