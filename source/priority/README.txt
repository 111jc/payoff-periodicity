梁家聪（Jiacong Liang）｜研究稿 v1.0｜版本与时间凭证

上一级的 SHA256SUMS.txt 列出该版两份 PDF、Lean 证明、核验程序、复现日志和研究记录的 SHA-256。commitment.txt 将该清单的摘要与 32 字节随机盐绑定。request.tsq 是以 commitment.txt 的 SHA-256 生成的 RFC 3161 时间戳请求，包含随机 nonce 和索取签发证书的标志。服务端若收到请求，得到的是承诺摘要和协议字段。

可以用以下命令核对本地文件，在本目录执行。

    openssl dgst -sha256 ../SHA256SUMS.txt
    openssl dgst -sha256 commitment.txt
    openssl ts -query -in request.tsq -text

第一条的结果应等于 commitment.txt 的 manifest_sha256。第二条的结果应等于第三条中 Message data 的 32 个字节。再按清单核对实际 PDF、证明和其他载荷。

取得经可信时间戳机构签署的 reply.tsr 后，下面的命令可检查签发时间、签名、证书链及其与该请求的绑定关系。roots.pem 和 chain.pem 须使用签发机构相应的可信根和中间证书。

    openssl ts -reply -in reply.tsr -text
    openssl ts -verify -queryfile request.tsq -in reply.tsr -CAfile roots.pem -untrusted chain.pem

本地时间戳请求本身不包含第三方签名，也不能证明交给了某个机构。签署回执能支持内容在某时已存在。署名、身份、学术贡献和首次公开另由文稿、平台版本记录及其他证据说明。
