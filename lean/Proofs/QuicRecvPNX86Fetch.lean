import Expected.QuicRecvPNX86_64

namespace Quic.RecvPN.X86_64

open X86 Quic.Baseline
open Linked (addr)

set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

theorem receiverStarts : receiverEncodings.map Prod.fst = Linked.recvX86.starts := by
  decide +kernel

theorem receiverBytes : receiverEncodings.flatMap (·.2.1) = Linked.recvX86.bytes := by
  decide +kernel

theorem insertBytes : Quic.RangeInsert.X86_64.image = Linked.insertX86.bytes := by
  decide +kernel

theorem removeBytes : Quic.RangeRemove.X86_64.image = Linked.removeX86.bytes := by
  decide +kernel

theorem address_add (base : Address) (a b : Nat) :
    addr (addr base a) b = addr base (a + b) := by
  simp [addr, BitVec.ofNat_add, BitVec.add_assoc]

theorem receiverFetchAt {base : Address} {s : Cpu}
    (loaded : HasImage s.mem base Linked.recvX86.bytes)
    (i : Fin receiverEncodings.length) (pc : s.rip = addr base receiverEncodings[i].1) :
    fetchReceiver base s = some receiverEncodings[i].2.2 := by
  let row := receiverEncodings[i]
  have checked : ∀ j : Fin receiverEncodings.length,
      let r := receiverEncodings[j]
      r.1 < 2^64 ∧ r.2.2.len = r.2.1.length ∧
      r.1 + r.2.1.length ≤ Linked.recvX86.bytes.length ∧
      (Linked.recvX86.bytes.drop r.1).take r.2.1.length = r.2.1 ∧
      receiverEncodings.find? (fun entry => entry.1 == r.1) = some r := by
    decide +kernel
  obtain ⟨hn, hwidth, hf, hs, hsite⟩ := checked i
  change s.rip = addr base row.1 at pc
  have relative : (s.rip - base).toNat = row.1 := by
    rw [pc]
    unfold addr
    rw [BitVec.add_comm base, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  have same : liveBytes s.mem s.rip row.2.1.length = row.2.1 := by
    change (Linked.recvX86.bytes.drop row.1).take row.2.1.length = row.2.1 at hs
    apply Eq.trans ?_ hs
    unfold liveBytes
    apply List.ext_getElem
    · have hf' : row.1 + row.2.1.length ≤ Linked.recvX86.bytes.length := hf
      simp only [List.length_map, List.length_range, List.length_take, List.length_drop]
      rw [Nat.min_eq_left (show row.2.1.length ≤ Linked.recvX86.bytes.length - row.1 by omega)]
    · intro j h1 _
      have hj : j < row.2.1.length := by simpa using h1
      have hf' : row.1 + row.2.1.length ≤ Linked.recvX86.bytes.length := hf
      rw [List.getElem_map, List.getElem_range, pc, address_add, loaded _ (by omega),
        List.getElem_take, List.getElem_drop]
      simp [List.getElem!_eq_getElem?_getD,
        List.getElem?_eq_getElem (show row.1 + j < Linked.recvX86.bytes.length by omega)]
  unfold fetchReceiver
  rw [relative, hsite]
  change (if liveBytes s.mem s.rip row.2.2.len == row.2.1 then some row.2.2 else none) = some row.2.2
  rw [hwidth, same]
  simp

end Quic.RecvPN.X86_64
