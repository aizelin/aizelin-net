# Lu par build.sh et build-impl.sh.
attendus() { # théorèmes annoncés, par module
  case $1 in
    spec/Crc32) echo crc32_poly crc_spec_unique crc32_tab_correct burst_detected single_bit_detected ;;
    spec/Checksum) echo byte_error_detected ;;
    spec/Frames) echo ip_strict_vs_rfc ip_bad_sum_refused ip_wrong_field_refused ip_byte_error_refused dec_enc_udp enc_dec_udp \
      dec_enc_ip enc_dec_ip dec_enc_arp enc_dec_arp dec_enc_eth enc_dec_eth udp_strict_vs_rfc udp_sum_verifies \
      udp_emitted_verifies udp_bad_sum_refused udp_byte_error_refused ;;
    spec/Stack) echo dec_enc_frame enc_dec_frame burst_refused ;;
    proofs/ChecksumC) echo inet_sum_ok ip_ok_ok ;;
    proofs/ChecksumE2E) echo inet_sum_binary ip_ok_binary recall_net_loaded ;;
    proofs/ChecksumWitness) echo witness_ip_ok witness_ip_refused witness_udp_odd computed_runs \
      witness_net_deux_appels noexec_net_echoue ;;
    proofs/Crc32C) echo crc32_ok ;;
    proofs/Crc32Witness) echo crc_vecteur crc_vide crc_tour crc_faux ;;
    proofs/Crc32E2E) echo crc32_binary recall_loaded taille_crc ;;
    proofs/Crc32E2EWitness) echo witness_crc witness_crc_faux witness_crc_vide computed_crc \
      witness_crc_deux_appels noexec_echoue ;;
  esac
}
restreints() { # théorèmes tenus à moins d'axiomes que leur module, par module et niveau (aucun, fonctionnelle)
  case $1/$2 in
    proofs/Crc32Witness/aucun) echo crc_vecteur crc_vide crc_tour crc_faux ;;
    proofs/ChecksumE2E/aucun) echo recall_net_loaded ;;
    proofs/ChecksumWitness/fonctionnelle) echo noexec_net_echoue ;;
    proofs/Crc32E2E/aucun) echo recall_loaded taille_crc ;;
    proofs/Crc32E2EWitness/fonctionnelle) echo computed_crc noexec_echoue ;;
  esac
}
